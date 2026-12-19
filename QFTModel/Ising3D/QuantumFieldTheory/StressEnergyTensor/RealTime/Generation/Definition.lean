module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-! Generating the spin-flip even part of the magnetic theory. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The global spin flip is fixed on the cyclic family of magnetic words. -/
def IsSpinFlip (J : JointField 2 H Label) (Γ : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ v : List RealTest,
    Γ (J.scalarVector none v) = (-1 : ℂ) ^ v.length • J.scalarVector none v

/-- Vacuum vectors of pure stress words. The empty word gives the vacuum. -/
def stressWord (J : JointField 2 H Label)
    (w : List (JointField.Letter 2 (Fin 3 × Fin 3))) : H :=
  J.vector (w.map fun a => (stressLabel a.1.1 a.1.2, a.2))

/-- A global statement about vectors, without restrictions on the test supports. -/
def GeneratesEvenSpace (J : JointField 2 H Label) (Γ : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ ξ : H, ξ ∈ (Submodule.span ℂ (Set.range (stressWord J))).topologicalClosure ↔ Γ ξ = ξ

/-- A bounded self-adjoint test operator is in the commutant of the local
stress algebra exactly when it preserves all these closed graphs. -/
def PreservesStressGraphs (J : JointField 2 H Label) (O : Set (Point 2))
    (A : H →L[ℂ] H) : Prop :=
  ∀ f : Fin 3 × Fin 3 → RealTest, (∀ k, HasCompactSupport ⇑(f k) ∧ tsupport ⇑(f k) ⊆ O) →
    let B := J.smearTensor stressLabel (fun k => JointField.complexify (f k))
    ∀ v ∈ B.closure.graph, (A v.1, A v.2) ∈ B.closure.graph

/-- Equality of bounded operator algebras on the entire magnetic Hilbert space.
The right side generates its algebra using stress smearings inside O alone. -/
def GeneratesEvenAlgebra (J : JointField 2 H Label) (Γ : H ≃ₗᵢ[ℂ] H)
    (M : Set (Point 2) → VonNeumannAlgebra H) (O : Set (Point 2)) : Prop :=
  ∀ B : H →L[ℂ] H,
    (B ∈ M O ∧ ∀ ξ, Γ (B ξ) = B (Γ ξ)) ↔
      ∀ A : H →L[ℂ] H, IsSelfAdjoint A → PreservesStressGraphs J O A → A * B = B * A

/-- All proper orthochronous Poincaré images of the standard right wedge. -/
def wedge (L : Tensor) (a : Point 2) : Set (Point 2) :=
  (fun x => L.mulVec x + a) '' {x : Point 2 | |x 0| < x 1}

/-- The same spin flip and the same fields work in every region. -/
structure GeneratesEvenTheory (J : JointField 2 H Label) (Γ : H ≃ₗᵢ[ℂ] H)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop where
  flip : IsSpinFlip J Γ
  space : GeneratesEvenSpace J Γ
  wedges : ∀ L : Tensor, IsProperOrthochronous L → ∀ a : Point 2,
    GeneratesEvenAlgebra J Γ M (wedge L a)
  diamonds : ∀ p q : Point 2, q - p ∈ openFutureCone 2 →
    GeneratesEvenAlgebra J Γ M (doubleCone p q)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
end
