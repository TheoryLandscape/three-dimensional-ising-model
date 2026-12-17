module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Minkowski space in standard coordinates

A vector has one time coordinate at index 0 and d spatial coordinates.
The metric has signature (−,+,…,+). Its complexification is bilinear,
so the Lorentz condition uses the transpose even over ℂ.

The definitions below use only coordinates and matrices. They apply before
choosing a field, test space or representation of spacetime symmetries.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Foundation.Minkowski

open Matrix

variable {d : ℕ}

/-- The metric matrix η, with the same signs over ℝ and ℂ. -/
def metric (K : Type*) [CommRing K] (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  diagonal fun μ => if μ = 0 then -1 else 1

/-- The Minkowski square xᵀηx. -/
def square (x : Point d) : ℝ :=
  x ⬝ᵥ (metric ℝ d *ᵥ x)

/-- A spacelike displacement. -/
def Spacelike (x : Point d) : Prop :=
  0 < square x

/-- The open future cone of timelike displacements. -/
def openFutureCone (d : ℕ) : Set (Point d) :=
  {x | 0 < x 0 ∧ square x < 0}

/-- The closed future cone includes null vectors and the origin. -/
def closedFutureCone (d : ℕ) : Set (Point d) :=
  {x | 0 ≤ x 0 ∧ square x ≤ 0}

/-- A proper Lorentz matrix over the given scalar ring. -/
def IsProperLorentz {K : Type*} [CommRing K] (L : Matrix (Fin (d + 1)) (Fin (d + 1)) K) : Prop :=
  Lᵀ * metric K d * L = metric K d ∧ L.det = 1

/-- The real proper orthochronous Lorentz group, in its defining representation. -/
def IsProperOrthochronous (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) : Prop :=
  IsProperLorentz L ∧ 1 ≤ L 0 0

/-- The adjoint for η. On a Lorentz matrix it equals the inverse. -/
def metricAdjoint {K : Type*} [CommRing K] (L : Matrix (Fin (d + 1)) (Fin (d + 1)) K) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
  metric K d * Lᵀ * metric K d

end QFTInfra.Foundation.Minkowski
end
