module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! The kinematic conditions on three identical stress tensors in three
Euclidean dimensions. All formulae are restricted to distinct points. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint

open QFTInfra.Foundation
open scoped BigOperators ContDiff

/-- Three tensor slots, with one matrix polarization in each slot. -/
abbrev Kernel : Type :=
  Config 2 3 → MultilinearMap (RingHom.id ℝ) (fun _ : Fin 3 => Tensor) ℝ

/-- Restrict the mixed family to three stresses and no magnetic fields. -/
def ofMixed (K : MixedKernel) : Kernel :=
  fun x => K 3 0 x Fin.elim0

/-- Longitudinal polarization about the third axis. -/
def longitudinal : Tensor := Matrix.diagonal ![-(1 / 2), -(1 / 2), 1]

/-- Difference of the two transverse diagonal polarizations. -/
def transverse : Tensor := Matrix.diagonal ![1, -1, 0]

/-- Three collinear points with the conventional factor eight times
the cube of the area of the unit sphere. -/
def axial (K : Kernel) (A B C : Tensor) : ℝ :=
  let n : Point 2 := Pi.single 2 1
  8 * (4 * Real.pi) ^ 3 * K ![-n, 0, n] ![A, B, C]

/-- Kinematic conditions for an ordinary, reflection-covariant stress
tensor of dimension three. No choice of tensor structures is assumed. -/
structure IsAdmissible (K : Kernel) : Prop where
  /-- Joint smoothness on distinct configurations. -/
  smooth : ∀ A : Fin 3 → Tensor, ContDiffOn ℝ ∞ (fun x => K x A) {x | Function.Injective x}
  /-- Each slot is symmetric and has zero trace. -/
  symmetricTraceless : ∀ x : Config 2 3, Function.Injective x →
    ∀ (A : Fin 3 → Tensor) (i : Fin 3),
      K x (Function.update A i (A i).transpose) = K x A ∧
      K x (Function.update A i 1) = 0
  /-- Permute positions and polarizations together. -/
  permute : ∀ x : Config 2 3, Function.Injective x → ∀ (A : Fin 3 → Tensor)
    (σ : Equiv.Perm (Fin 3)), K (x ∘ σ) (A ∘ σ) = K x A
  /-- The divergence vanishes in every slot. -/
  conserved : ∀ x : Config 2 3, Function.Injective x →
    ∀ (A : Fin 3 → Tensor) (i b : Fin 3),
      (∑ d : Fin 3, fderiv ℝ (fun u : Point 2 =>
        K (Function.update x i u) (Function.update A i (Matrix.single d b 1)))
        (x i) (Pi.single d 1)) = 0
  /-- Simultaneous similarities, including orientation reversal. -/
  similarity : ∀ x : Config 2 3, Function.Injective x →
    ∀ (A : Fin 3 → Tensor) (Q : Tensor) (v : Point 2) (r : ℝ),
      Q.transpose * Q = 1 → 0 < r →
      K (fun i => r • Q.mulVec (x i) + v) (fun i => transform Q (A i)) =
        r ^ (-(9 : ℝ)) * K x A
  /-- Unit inversion away from its pole. -/
  inversion : ∀ x : Config 2 3, Function.Injective x →
    ∀ A : Fin 3 → Tensor, (∀ i, x i ≠ 0) →
      K (fun i => (radius (x i) ^ 2)⁻¹ • x i)
        (fun i => transform (inversionMatrix (x i)) (A i)) =
          (∏ i, radius (x i) ^ 6) * K x A

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint
end
