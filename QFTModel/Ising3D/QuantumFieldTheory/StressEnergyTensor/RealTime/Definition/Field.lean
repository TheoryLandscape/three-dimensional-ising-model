module

public import QFTInfra.WightmanAxiom.LocalAlgebra
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-!
# The magnetic representation and a local tensor

The magnetic words fix the representation and its local net. A second
joint field may use a different invariant domain. No radial state,
energy bound, Ward normalization or spin-flip character is specified
for a tensor being compared.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom

/-- The magnetic component is the empty label. A pair of covariant
spacetime indices labels a component of the stress tensor. -/
abbrev Label : Type := Option (Fin 3 × Fin 3)

/-- The nine components of the tensor in the magnetic realization. -/
def stressLabel : JointField.TensorLabel 2 Label := fun i j => some (i, j)

/-- The chronological future of the first tip inside the past of the second. -/
def doubleCone (p q : Point 2) : Set (Point 2) :=
  {x | x - p ∈ openFutureCone 2 ∧ q - x ∈ openFutureCone 2}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type*}

/-- A Hermitian scalar and a Hermitian conserved tensor on a joint
Wightman domain. Each spacetime motion acts on both by the same unitary. -/
structure IsTensorField (J : JointField 2 H Λ) (σ : Λ) (S : JointField.TensorLabel 2 Λ)
    (Δ : ℝ) (W : JointDistribution 2 Λ) : Prop where
  regular : J.IsRegular
  locality : J.IsLocal
  represents : J.Represents W
  spectral : JointSpectralSupport W
  scalar : J.adjoint σ = σ
  tensor : ∀ i j, J.adjoint (S i j) = S i j
  conservation : J.ConservedTensor S
  translation : ∀ a : Point 2, ∃ U : H ≃ₗᵢ[ℂ] H,
    J.Preserves U ∧ J.Translates U a σ ∧ ∀ i j, J.Translates U a (S i j)
  lorentz : ∀ L : Tensor, IsProperOrthochronous L → ∃ U : H ≃ₗᵢ[ℂ] H,
    J.Preserves U ∧ J.TransformsScalar U L σ ∧ J.TransformsTensor U L S
  dilation : ∀ r : ℝ, 0 < r → ∃ U : H ≃ₗᵢ[ℂ] H,
    J.Preserves U ∧ J.Scales U r Δ σ ∧ ∀ i j, J.Scales U r 3 (S i j)

/-- Every compactly supported component smearing belongs, in the sense
of closed operator affiliation, to the algebra of the same double cone. -/
def LocallyAffiliated (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop :=
  ∀ p q : Point 2, q - p ∈ openFutureCone 2 →
    ∀ i j, J.AffiliatedOn (S i j) (doubleCone p q) (M (doubleCone p q))

/-- Affiliation tested only with real windows. This is sufficient for
comparison with another Hermitian field. -/
def RealAffiliatedOn (J : JointField 2 H Λ) (l : Λ) (O : Set (Point 2))
    (M : VonNeumannAlgebra H) : Prop :=
  ∀ f : RealTest, HasCompactSupport ⇑f → tsupport ⇑f ⊆ O →
    IsAffiliated (J.letterOp (l, JointField.complexify f)) M

/-- The localization hypothesis on an arbitrary tensor uses only the
closures of real component smearings. -/
def LocallyRealAffiliated (J : JointField 2 H Λ) (S : JointField.TensorLabel 2 Λ)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop :=
  ∀ p q : Point 2, q - p ∈ openFutureCone 2 →
    ∀ i j, RealAffiliatedOn J (S i j) (doubleCone p q) (M (doubleCone p q))

/-- The scalar distribution and all real scalar words specify the
magnetic vacuum representation. Its algebra uses only those words. -/
structure IsMagneticRepresentation (R : WightmanFamily 2)
    (J : JointField 2 H Label) (W : JointDistribution 2 Label)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop where
  magnetic : ∀ n, ⇑(W n (fun _ => none)) = R.W n
  cyclic : Dense (Submodule.span ℂ (Set.range (J.scalarVector none)) : Set H)
  algebra : ∀ O, IsOpen O → J.IsScalarAlgebra none O (M O)

/-- One real multiple for all compact complex tensor tests. The sum is
formed on each field's own joint domain before the graphs are closed. -/
def UniqueLocalTensor (J : JointField 2 H Label)
    (M : Set (Point 2) → VonNeumannAlgebra H) (Δ : ℝ) : Prop :=
  ∀ (Λ : Type) (Y : JointField 2 H Λ) (σ : Λ) (S : JointField.TensorLabel 2 Λ)
    (V : JointDistribution 2 Λ), IsTensorField Y σ S Δ V →
    (∀ v, Y.scalarVector σ v = J.scalarVector none v) → LocallyRealAffiliated Y S M →
    ∃! c : ℝ, ∀ f : Fin 3 × Fin 3 → SchwartzMap (Point 2) ℂ,
      (∀ k, HasCompactSupport ⇑(f k)) →
      (Y.smearTensor S f).closure = ((c : ℂ) • J.smearTensor stressLabel f).closure

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
end
