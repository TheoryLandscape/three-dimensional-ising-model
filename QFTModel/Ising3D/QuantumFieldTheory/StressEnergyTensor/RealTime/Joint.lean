module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition

/-! One realization for the lattice stress, its operator products and the
conformal action on the magnetic vacuum space. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Generation OperatorProduct PrimaryField Ward

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuation reads every separated lattice correlation, including
equal Euclidean times and every ordering of the stress and spin insertions. -/
def ReadsStress (K : SeparatedKernel Label) (T : StressInsertion) : Prop :=
  ∀ {k m n : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    K n (orderedLabels i j e) (fun u => Sum.elim x y (e u)) =
      (∏ v, wickFactor (i v) (j v)) *
      (T.kernel k m x y (fun v => Matrix.single (i v) (j v) 1) : ℂ)

/-- Fix the ten conformal motions before varying the background fields.
Within each extension a single continuation carries both the magnetic
pair limit and the Ward flux. On the original fields this is exactly K. -/
def JointAction (J : JointField 2 H Label) (M : Set (Point 2) → VonNeumannAlgebra H)
    (Δ C : ℝ) (K : SeparatedKernel Label) : Prop :=
  ∃ U : Fin 10 → ℝ → H →L[ℂ] H, IsGeometric J Δ U ∧
    (∀ (Λ : Type) (Y : JointField 2 H Λ) (σ : Λ)
      (τ : JointField.TensorLabel 2 Λ) (V : JointDistribution 2 Λ), ExtendsStress J Y σ τ V →
      HasWordAction Y M U ∧
      ∃ (L : SeparatedKernel Λ) (δ : Response Λ), IsContinuation V L ∧
        UniformLimit Δ C L σ τ ∧ HasGeometricResponse Y M U L δ ∧ HasFluxLaw Y M τ L δ) ∧
    HasWordAction J M U ∧
    ∃ δ : Response Label, HasGeometricResponse J M U K δ ∧ HasFluxLaw J M stressLabel K δ

/-- Properties of one stress tensor. The Hilbert space, joint field,
vacuum distributions, local net and continuation are fixed throughout. -/
structure IsJointStressTheory (R : WightmanFamily 2) (Δ : ℝ) (T : StressInsertion) (C : ℝ)
    (J : JointField 2 H Label) (W : JointDistribution 2 Label)
    (M : Set (Point 2) → VonNeumannAlgebra H) (K : SeparatedKernel Label) : Prop where
  /-- The stress is nonzero and local on the original magnetic representation. -/
  realizes : Realizes R Δ T.kernel J W M
  /-- Every admissible local stress is a real multiple of this one. -/
  unique : UniqueLocalTensor J M Δ
  /-- The same joint distributions have a common Euclidean continuation. -/
  continuation : IsContinuation W K
  /-- Its separated components coincide with the lattice readings. -/
  lattice : ReadsStress K T
  /-- The original spin and stress fields form an admissible background. -/
  original : ExtendsStress J J none stressLabel W
  /-- All original slots participate in the local Ward identities. -/
  localLabels : ∀ n (l : Fin n → Label), LocalLabels J M l
  /-- A close magnetic pair recovers this stress uniformly in direction. -/
  pair : UniformLimit Δ C K none stressLabel
  /-- The same recovery holds for every continuation of any allowed extension. -/
  uniform : ∀ {Λ : Type} {Y : JointField 2 H Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {V : JointDistribution 2 Λ}, ExtendsStress J Y σ τ V → ∀ {L : SeparatedKernel Λ},
      IsContinuation V L → UniformLimit Δ C L σ τ
  /-- Magnetic pair recovery and conformal charges agree in every extension. -/
  action : JointAction J M Δ C K
  /-- No nonzero conserved primary of integer spin at least three occurs. -/
  higherSpin : NoHigherSpin J Δ
  /-- One spin flip identifies the even vectors and the even local algebras. -/
  generation : ∃ Γ : H ≃ₗᵢ[ℂ] H, GeneratesEvenTheory J Γ M

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
end
