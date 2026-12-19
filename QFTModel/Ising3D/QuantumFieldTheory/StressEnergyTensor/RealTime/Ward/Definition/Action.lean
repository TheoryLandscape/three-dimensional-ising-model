module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Geometry
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-!
# Reading an infinitesimal geometric action without a flux

A real-time comparison differentiates two scalar pairings, leaving the
smeared field on fixed vectors. In imaginary time an insertion point
is isolated by taking the difference of the readings at adjacent cuts.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped Topology InnerProductSpace

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {n : ℕ}

/-- A local component or its formal adjoint may supply the affiliated closure. -/
def LocalLabels (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (l : Fin n → Λ) : Prop :=
  ∀ i (p q : Point 2), q - p ∈ Minkowski.openFutureCone 2 →
    let O := doubleCone p q
    Y.AffiliatedOn (l i) O (M O) ∨ Y.AffiliatedOn (Y.adjoint (l i)) O (M O)

/-- Move the part of a vector word starting at a chosen letter and
subtract the motion of the part strictly to its right. -/
def weakSlot (Y : JointField 2 H Λ) (U : ℝ → H →L[ℂ] H)
    (l : Fin n → Λ) (f : Fin n → RealTest) (i : Fin n) (ξ : Y.domain) (t : ℝ) : ℂ :=
  let w := List.ofFn (fun j => (l j, JointField.complexify (f j)))
  let a := Y.word (Y.starWord (w.take i.val)) ξ
  let b := Y.word (w.drop (i.val + 1)) Y.vacuum
  let F := Y.act (l i) (JointField.complexify (f i))
  let G := Y.act (Y.adjoint (l i)) (JointField.conjugate (JointField.complexify (f i)))
  ⟪a.val, U t (F b).val⟫_ℂ - ⟪(G a).val, U t b.val⟫_ℂ

/-- Strong differentiability on compact local words. All individual weak
derivatives exist and sum to the matrix element of the strong derivative. -/
def HasWordAction (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (U : Fin 10 → ℝ → H →L[ℂ] H) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Λ), LocalLabels Y M l →
    ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → ∀ k : Fin 10,
    ∃ v : H, HasDerivAt (fun t => U k t (Y.wordVector l (fun i => JointField.complexify (f i))))
      v 0 ∧ ∀ ξ : Y.domain,
        (∀ i, DifferentiableAt ℝ (weakSlot Y (U k) l f i ξ) 0) ∧
        ⟪ξ.val, v⟫_ℂ = ∑ i, deriv (weakSlot Y (U k) l f i ξ) 0

/-- Vector-valued tube functions for all ordered joint words. -/
abbrev Vectors (H Λ : Type*) : Type _ :=
  (n : ℕ) → (Fin n → Λ) → ComplexConfig 2 n → H

/-- The vector functions have the prescribed weak boundary values on
compact products, including the vacuum at order zero. -/
structure HasVectorBoundary (Y : JointField 2 H Λ) (P : Vectors H Λ) : Prop where
  holo : ∀ n l (L : H →L[ℂ] ℂ),
    DifferentiableOn ℂ (fun z => L (P n l z)) (forwardTube 2 n)
  limit : ∀ n l (L : H →L[ℂ] ℂ) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) → ∀ η : Config 2 n, ForwardDirection η →
      Tendsto (fun ε : ℝ => ∫ x, L (P n l (approach x η ε)) * ∏ i, (f i (x i) : ℂ))
        (𝓝[>] 0) (𝓝 (L (Y.wordVector l (fun i => JointField.complexify (f i)))))

/-- The change in a single slot as a function of the Euclidean points. -/
abbrev Response (Λ : Type*) : Type _ :=
  (n : ℕ) → (Fin n → Λ) → Config 2 n → Fin n → ConformalCharge.Generator → ℂ

/-- The variation is determined at every strictly ordered configuration
by the unitary motion of the entire suffix across every cut. -/
def CutAction (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (U : Fin 10 → ℝ → H →L[ℂ] H) (K : SeparatedKernel Λ)
    (P : Vectors H Λ) (δ : Response Λ) : Prop :=
  ∀ (n m : ℕ) (l : Fin (n + m) → Λ), LocalLabels Y M l →
    ∀ (x : Config 2 (n + m)), StrictMono (fun i => x i 0) → ∀ a : ℝ,
    (∀ i : Fin n, x (Fin.castAdd m i) 0 < a) →
    (∀ j : Fin m, a < x (Fin.natAdd n j) 0) →
    let L := P n (fun i => Y.adjoint (l (Fin.castAdd m i.rev)))
      (wickRotate fun i : Fin n =>
        let y := x (Fin.castAdd m i.rev)
        ![a - y 0, y 1, y 2])
    let R := P m (fun j => l (Fin.natAdd n j))
      (wickRotate fun j : Fin m =>
        let y := x (Fin.natAdd n j)
        ![y 0 - a, y 1, y 2])
    ⟪L, R⟫_ℂ = K (n + m) l x ∧
    (∀ k, DifferentiableAt ℝ (fun t => ⟪L, U k t R⟫_ℂ) 0) ∧
    ∀ g : ConformalCharge.Generator,
      (∑ k, coefficient g a k * deriv (fun t => ⟪L, U k t R⟫_ℂ) 0) =
      ∑ j : Fin m, δ (n + m) l x (Fin.natAdd n j) g

/-- Extend slot readings to coincident times at distinct points, keeping
the labels attached to the points under a simultaneous permutation. -/
structure HasGeometricResponse (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (U : Fin 10 → ℝ → H →L[ℂ] H) (K : SeparatedKernel Λ) (δ : Response Λ) : Prop where
  continuous : ∀ n (l : Fin n → Λ), LocalLabels Y M l → ∀ i g,
    ContinuousOn (fun x => δ n l x i g) {x | Function.Injective x}
  permutation : ∀ n (l : Fin n → Λ), LocalLabels Y M l →
    ∀ x, Function.Injective x → ∀ (e : Equiv.Perm (Fin n)) i g,
      δ n (l ∘ e) (x ∘ e) i g = δ n l x (e i) g
  cut : ∃ P : Vectors H Λ, HasVectorBoundary Y P ∧ CutAction Y M U K P δ

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
end
