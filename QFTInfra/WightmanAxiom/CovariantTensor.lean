module

public import QFTInfra.WightmanAxiom.JointField

/-!
# Scalar and rank-two tensor components in the same representation

A motion acts on test arguments by the inverse coordinate map. For a
covariant index the component coefficient is the corresponding column
of the forward Lorentz matrix. Each condition refers to the supplied
unitary. Neither conformal primarity nor a reflection law is assumed.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.WightmanAxiom.JointField

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Label : Type*} (J : JointField d H Label)

/-- One field component for every ordered pair of spacetime indices. -/
abbrev TensorLabel (d : ℕ) (Label : Type*) : Type _ :=
  Fin (d + 1) → Fin (d + 1) → Label

/-- A unitary preserving the vacuum and mapping the common domain onto itself. -/
structure Preserves (U : H ≃ₗᵢ[ℂ] H) : Prop where
  /-- The distinguished vector is fixed. -/
  vacuum : U J.vacuum.val = J.vacuum.val
  /-- The inverse preserves the domain as well. -/
  domain : ∀ ξ : H, U ξ ∈ J.domain ↔ ξ ∈ J.domain

/-- Translation by a real spacetime displacement for a single component. -/
def Translates (U : H ≃ₗᵢ[ℂ] H) (a : Point d) (l : Label) : Prop :=
  ∀ f g : SchwartzMap (Point d) ℂ, (∀ x, g x = f (x - a)) →
    ∀ ξ η : J.domain, U ξ.val = η.val → U (J.act l f ξ).val = (J.act l g η).val

/-- A scalar under the specified proper orthochronous transformation. -/
def TransformsScalar (U : H ≃ₗᵢ[ℂ] H) (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (l : Label) : Prop :=
  ∀ f g : SchwartzMap (Point d) ℂ, (∀ x, g x = f ((metricAdjoint L).mulVec x)) →
    ∀ ξ η : J.domain, U ξ.val = η.val → U (J.act l f ξ).val = (J.act l g η).val

/-- The two lower indices transform with the same Lorentz matrix.
The right side is a sum in the original Hilbert space. -/
def TransformsTensor (U : H ≃ₗᵢ[ℂ] H) (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
    (S : TensorLabel d Label) : Prop :=
  ∀ f g : SchwartzMap (Point d) ℂ, (∀ x, g x = f ((metricAdjoint L).mulVec x)) →
    ∀ ξ η : J.domain, U ξ.val = η.val → ∀ i j,
      U (J.act (S i j) f ξ).val =
        ∑ r, ∑ s, ((L r i : ℂ) * (L s j : ℂ)) • (J.act (S r s) g η).val

/-- Scaling by a positive factor, with the inverse volume included in
the test. The scale dimension is independent of the spacetime dimension. -/
def Scales (U : H ≃ₗᵢ[ℂ] H) (r Δ : ℝ) (l : Label) : Prop :=
  0 < r ∧ ∀ f g : SchwartzMap (Point d) ℂ,
    (∀ x, g x = (r ^ (Δ - (d + 1 : ℝ)) : ℝ) * f (r⁻¹ • x)) →
    ∀ ξ η : J.domain, U ξ.val = η.val → U (J.act l f ξ).val = (J.act l g η).val

/-- Distributional symmetry, vanishing Minkowski trace and conservation
on the given common domain. Time is coordinate zero. -/
structure ConservedTensor (S : TensorLabel d Label) : Prop where
  /-- Interchanging the two tensor indices preserves every smearing. -/
  symmetric : ∀ i j f ξ, J.act (S i j) f ξ = J.act (S j i) f ξ
  /-- The time-time component equals the sum of the spatial diagonal entries. -/
  traceless : ∀ f ξ, (J.act (S 0 0) f ξ).val =
    ∑ k : Fin d, (J.act (S k.succ k.succ) f ξ).val
  /-- The time derivative and the spatial divergence agree for each column. -/
  conserved : ∀ j (f : SchwartzMap (Point d) ℂ) ξ,
    (J.act (S 0 j) (LineDeriv.lineDerivOp (Pi.single 0 1 : Point d) f) ξ).val =
    ∑ k : Fin d, (J.act (S k.succ j)
      (LineDeriv.lineDerivOp (Pi.single k.succ 1 : Point d) f) ξ).val

end QFTInfra.WightmanAxiom.JointField
end
