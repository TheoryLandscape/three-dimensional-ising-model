module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice

/-! Mixed Schwinger functions at distinct Euclidean points, with matrix
polarizations in the stress slots. Similarities and unit inversion act on
every slot. Time reflection acts on both indices of every reflected tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom (timeReflectionN)
open scoped ContDiff
open scoped BigOperators Topology

/-- A mixed configuration is separated across both species and within each one. -/
def IsSeparated {k m : ℕ} (x : Config 2 k) (y : Config 2 m) : Prop :=
  Function.Injective (Fin.append x y)

/-- The k-stress, m-magnetization kernels, multilinear in the k matrices.
Only their restrictions to separated configurations enter the statement. -/
abbrev MixedKernel : Type :=
  (k m : ℕ) → Config 2 k → Config 2 m →
    MultilinearMap (RingHom.id ℝ) (fun _ : Fin k => Tensor) ℝ

/-- Forget all stress slots to recover the magnetic kernels. -/
def magneticKernel (K : MixedKernel) : CorrelationKernel :=
  fun m y => K 0 m Fin.elim0 y Fin.elim0

/-- The same lattice polynomial gives every separated moment on the full
positive mesh filter. Nearest sites may be chosen independently in each slot. -/
def HasSeparatedLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site),
      (∀ a, 0 < a → IsNearest a x (p a) ∧ IsNearest a y (q a)) →
      Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0) (𝓝 (K k m x y A))

/-- Smoothness in all positions off the coincidence diagonals. -/
def IsSmoothOffDiagonal (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (A : Fin k → Tensor),
    ContDiffOn ℝ ∞ (fun p : Config 2 k × Config 2 m => K k m p.1 p.2 A)
      {p | IsSeparated p.1 p.2}

/-- Transposing one polarization leaves the kernel unchanged, and testing
that slot against the identity gives zero. -/
def IsSymmetricTraceless (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (i : Fin k),
      K k m x y (Function.update A i (A i).transpose) = K k m x y A ∧
      K k m x y (Function.update A i 1) = 0

/-- At each stress point the divergence in the first tensor index vanishes
away from every other insertion. All other polarizations stay fixed. -/
def IsConserved (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (i : Fin k) (b : Fin 3),
      (∑ d : Fin 3, fderiv ℝ
        (fun u : Point 2 => K k m (Function.update x i u) y
          (Function.update A i (Matrix.single d b 1))) (x i) (Pi.single d 1)) = 0

/-- Orthogonal part of the differential of inversion at a nonzero vector. -/
def inversionMatrix (x : Point 2) : Tensor :=
  1 - ((2 : ℝ) / radius x ^ 2) • Matrix.vecMulVec x x

/-- Rotate or reflect both indices of a polarization. -/
def transform (Q A : Tensor) : Tensor := Q * A * Q.transpose

/-- Mixed primary covariance of dimensions three and Δ under the same
generators as the magnetic conformal field, including orientation reversal. -/
def IsPrimary (Δ : ℝ) (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ A : Fin k → Tensor,
      (∀ (Q : Tensor) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
        K k m (fun i => r • Q.mulVec (x i) + v) (fun j => r • Q.mulVec (y j) + v)
            (fun i => transform Q (A i)) =
          r ^ (-(3 * (k : ℝ) + (m : ℝ) * Δ)) * K k m x y A) ∧
      ((∀ i, x i ≠ 0) → (∀ j, y j ≠ 0) →
        K k m (fun i => (radius (x i) ^ 2)⁻¹ • x i) (fun j => (radius (y j) ^ 2)⁻¹ • y j)
            (fun i => transform (inversionMatrix (x i)) (A i)) =
          (∏ i, radius (x i) ^ 6) * (∏ j, radius (y j) ^ (2 * Δ)) * K k m x y A)

/-- A product of distinct positive-time insertions. Either species can
be absent, and the empty product is allowed. -/
structure PositiveWord where
  /-- Number of stress insertions. -/
  k : ℕ
  /-- Number of magnetic insertions. -/
  m : ℕ
  /-- Stress positions. -/
  x : Config 2 k
  /-- Magnetic positions. -/
  y : Config 2 m
  /-- Matrix in each stress slot. -/
  polarization : Fin k → Tensor
  separated : IsSeparated x y
  stressTime : ∀ i, 0 < x i 0
  magneticTime : ∀ j, 0 < y j 0

/-- The reflected word lies in the negative half-space. Coordinate zero
is Euclidean time, as for the magnetic OS pairing. -/
def reflectedPairing (K : MixedKernel) (u v : PositiveWord) : ℝ :=
  let Q : Tensor := Matrix.diagonal ![-1, 1, 1]
  K (u.k + v.k) (u.m + v.m)
    (Fin.append (timeReflectionN 2 u.x) v.x) (Fin.append (timeReflectionN 2 u.y) v.y)
    (Fin.append (fun i => transform Q (u.polarization i)) v.polarization)

/-- Reflection positivity for arbitrary real linear combinations of mixed
words, with no common restriction on their lengths or field content. -/
def IsJointlyReflectionPositive (K : MixedKernel) : Prop :=
  ∀ (n : ℕ) (w : Fin n → PositiveWord) (c : Fin n → ℝ),
    0 ≤ ∑ i, ∑ j, c i * c j * reflectedPairing K (w i) (w j)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
