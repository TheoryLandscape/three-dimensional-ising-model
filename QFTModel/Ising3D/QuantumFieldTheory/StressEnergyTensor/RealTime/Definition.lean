module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import QFTInfra.WickRotationReconstruction.Definition

/-!
# The same stress in Euclidean and real time

A single joint distribution gives the boundary values in every order.
The Euclidean data determine its normalization at separated points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction

/-- Only differences enter the tube for a vacuum expectation. -/
def orderedTube (n : ℕ) : Set (ComplexConfig 2 n) :=
  {z | ∀ (i : Fin n) (hi : i.val + 1 < n),
    (fun a => (z ⟨i.val + 1, hi⟩ a - z i a).im) ∈ openFutureCone 2}

/-- Each covariant time index contributes one factor of minus i when
reading the real-time component at imaginary time. -/
def wickFactor (i j : Fin 3) : ℂ :=
  (-Complex.I) ^ ((if i = 0 then 1 else 0) + (if j = 0 then 1 else 0) : ℕ)

/-- Interleave the two species in the specified vacuum product order. -/
def orderedLabels {k m n : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m) :
    Fin n → Label :=
  fun a => Sum.elim (fun b => stressLabel (i b) (j b)) (fun _ => none) (e a)

/-- The full joint Schwartz distributions and all strictly ordered
Euclidean kernels are readings of the same holomorphic functions. -/
def Continues (W : JointDistribution 2 Label) (K : MixedKernel) : Prop :=
  ∀ (k m n : ℕ) (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m),
    ∃ F : ComplexConfig 2 n → ℂ,
      DifferentiableOn ℂ F (orderedTube n) ∧
      HasBoundaryValue F (W n (orderedLabels i j e)) ∧
      ∀ (x : Config 2 k) (y : Config 2 m),
        StrictMono (fun a => Sum.elim x y (e a) 0) →
        F (wickRotate (fun a => Sum.elim x y (e a))) =
          (∏ b, wickFactor (i b) (j b)) *
          (K k m x y (fun b => Matrix.single (i b) (j b) 1) : ℂ)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Affiliation for a real tensor test after its nine terms have been
summed on the invariant domain. -/
def TensorAffiliation (J : JointField 2 H Label)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop :=
  ∀ p q : Point 2, q - p ∈ openFutureCone 2 →
    ∀ f : Fin 3 × Fin 3 → RealTest,
      (∀ k, HasCompactSupport ⇑(f k) ∧ tsupport ⇑(f k) ⊆ doubleCone p q) →
      IsAffiliated (J.smearTensor stressLabel (fun k => JointField.complexify (f k)))
        (M (doubleCone p q))

/-- A local realization on the cyclic space of the magnetic field, with
its original net and the stress units of the given separated kernels. -/
structure Realizes (R : WightmanFamily 2) (Δ : ℝ) (K : MixedKernel)
    (J : JointField 2 H Label) (W : JointDistribution 2 Label)
    (M : Set (Point 2) → VonNeumannAlgebra H) : Prop where
  magnetic : IsMagneticRepresentation R J W M
  field : IsTensorField J none stressLabel Δ W
  continuation : Continues W K
  nonzero : ∃ (i j : Fin 3) (f : RealTest), HasCompactSupport ⇑f ∧
    (J.act (stressLabel i j) (JointField.complexify f) J.vacuum).val ≠ 0
  component : LocallyAffiliated J stressLabel M
  tensor : TensorAffiliation J M

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
end
