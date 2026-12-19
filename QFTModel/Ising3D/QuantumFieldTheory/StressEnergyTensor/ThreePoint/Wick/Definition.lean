module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Free three-dimensional stress cycles at separated points. Each
propagator includes its own inverse sphere area. Normal ordering keeps
only edges between distinct vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick

open Matrix QFTInfra.Foundation

/-- An ordered list of Cartesian derivative indices. -/
abbrev Word : Type := List (Fin 3)
/-- Complex matrices acting on two spinor components. -/
abbrev SpinMatrix : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- Symmetric trace-free polarization. -/
def project (A : Tensor) : Tensor :=
  (1 / 2 : ℝ) • (A + A.transpose) - (A.trace / 3) • (1 : Tensor)

/-- Outermost derivative first. -/
def differentiate : Word → (Point 2 → ℝ) → Point 2 → ℝ
  | [], f => f
  | i :: w, f => fun x => fderiv ℝ (differentiate w f) x (Pi.single i 1)

/-- Derivatives at the two independent endpoints of an edge. -/
def edge (f : Point 2 → Point 2 → ℝ) (x y : Point 2) (out inc : Word) : ℝ :=
  differentiate out (fun u => differentiate inc (f u) y) x

/-- Free massless scalar propagator in three dimensions. -/
def scalarProp (x y : Point 2) : ℝ := 1 / (4 * Real.pi * radius (x - y))

/-- The trace-free bilinear vertex with improvement coefficient 1/8. -/
def scalarVertex (A : Tensor) (f : Word → Word → ℝ) : ℝ :=
  ∑ i, ∑ j, project A i j *
    (3 / 4 * f [i] [j] - (f [i,j] [] + f [] [i,j]) / 8)

/-- Two contractions between the two real-scalar vertices. -/
def scalarPair (x y : Point 2) (A B : Tensor) : ℝ :=
  2 * scalarVertex A fun a a' => scalarVertex B fun b b' =>
    edge scalarProp x y a b' * edge scalarProp y x b a'

/-- Eight triangle pairings of the normal-ordered scalar bilinears. -/
def scalarTriple (x y z : Point 2) (A B C : Tensor) : ℝ :=
  8 * scalarVertex A fun a a' => scalarVertex B fun b b' => scalarVertex C fun c c' =>
    edge scalarProp x y a b' * edge scalarProp y z b c' * edge scalarProp z x c a'

/-- Two-component Euclidean Clifford matrices in the Pauli representation. -/
def slash (v : Point 2) : SpinMatrix :=
  !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1 : ℂ);
    (v 0 : ℂ) + Complex.I * (v 1 : ℂ), -(v 2 : ℂ)]

/-- Pauli gradient of minus the scalar propagator, differentiated on
both endpoints before the Clifford components are assembled. -/
def spinEdge (x y : Point 2) (out inc : Word) : SpinMatrix :=
  slash (fun i => edge (fun u v => -edge scalarProp u v [i] []) x y out inc)

/-- The difference acts on the outgoing and incoming spinor, respectively. -/
def spinVertex (A : Tensor) (f : SpinMatrix → Word → Word → ℝ) : ℝ :=
  ∑ i, ∑ j, project A i j / 2 *
    (f (slash (Pi.single i 1)) [j] [] - f (slash (Pi.single i 1)) [] [j])

/-- Fermionic two-point loop including its sign and Majorana weight. -/
def majoranaPair (x y : Point 2) (A B : Tensor) : ℝ :=
  -(1 / 2) * spinVertex A fun U a a' => spinVertex B fun V b b' =>
    (U * spinEdge x y a b' * V * spinEdge y x b a').trace.re

/-- One cyclic ordering of the three stress vertices. -/
def orientedTriple (x y z : Point 2) (A B C : Tensor) : ℝ :=
  spinVertex A fun U a a' => spinVertex B fun V b b' => spinVertex C fun W c c' =>
    (U * spinEdge x y a b' * V * spinEdge y z b c' * W * spinEdge z x c a').trace.re

/-- Both triangle orientations with the fermion-loop sign and the
one-half Majorana weight. -/
def majoranaTriple (x y z : Point 2) (A B C : Tensor) : ℝ :=
  -(1 / 2) * (orientedTriple x y z A B C + orientedTriple x z y A C B)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick
end
