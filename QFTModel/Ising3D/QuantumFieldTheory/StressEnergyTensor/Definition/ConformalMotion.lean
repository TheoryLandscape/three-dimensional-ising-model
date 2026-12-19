module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! Infinitesimal conformal transformations of Euclidean three-space. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge

open QFTInfra.Foundation Matrix

/-- A conformal Killing field in translation, rotation, dilation and
special conformal coordinates. -/
structure Generator where
  /-- Translation vector. -/
  b : Point 2
  /-- Infinitesimal rotation in the coordinate basis. -/
  R : Tensor
  /-- Dilation rate at the origin. -/
  rate : ℝ
  /-- Special conformal parameter. -/
  c : Point 2
  /-- The rotation preserves the Euclidean metric to first order. -/
  hR : R.transpose = -R

/-- The geometric velocity of an insertion. -/
def velocity (g : Generator) (u : Point 2) : Point 2 :=
  g.b + g.R.mulVec u + g.rate • u + (2 * (g.c ⬝ᵥ u)) • u - (radius u ^ 2) • g.c

/-- One third of the divergence of the velocity. -/
def dilation (g : Generator) (u : Point 2) : ℝ :=
  g.rate + 2 * (g.c ⬝ᵥ u)

/-- The antisymmetric part of the Jacobian, with the component index first. -/
def rotation (g : Generator) (u : Point 2) : Tensor :=
  g.R + (2 : ℝ) • (vecMulVec u g.c - vecMulVec g.c u)

/-- The part of the localized strain containing a derivative of the
cutoff. The other term is pure trace by the conformal Killing equation. -/
def strainWindow (g : Generator) (χ : RealTest) (u : Point 2) : Tensor :=
  Matrix.of fun i j =>
    (velocity g u i * partialTest j χ u + velocity g u j * partialTest i χ u) / 2

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge
end
