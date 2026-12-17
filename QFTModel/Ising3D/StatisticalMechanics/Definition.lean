module

public import QFTModel.Ising3D.Definition

/-! Spin correlations and smeared fourth cumulants on the critical lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics

open MeasureTheory
open scoped BigOperators Topology

/-- Two-point spin correlation in the critical free state. -/
def spinTwoPoint (ν : CriticalState) (x y : Site) : ℝ :=
  ∫ σ, spinValue σ x * spinValue σ y ∂ν.val.toMeasure

/-- The smallest product of two-point functions over the three pairings. -/
def minimumPairingProduct (ν : CriticalState) (x : Fin 4 → Site) : ℝ :=
  let G := fun i j => spinTwoPoint ν (x i) (x j)
  min (G 0 1 * G 2 3) (min (G 0 2 * G 1 3) (G 0 3 * G 1 2))

/-- Connected four-point function of the spins, including coincident sites. -/
def spinFourthCumulant (ν : CriticalState) (x : Fin 4 → Site) : ℝ :=
  centeredFourthCumulant ν.val.toMeasure (fun i σ => spinValue σ (x i))

/-- Fourth cumulant of four smeared lattice magnetizations at the same spacing. -/
def magnetizationFourthCumulant (ν : CriticalState) (a : ℝ) (f : Fin 4 → NormalizationTest) : ℝ :=
  centeredFourthCumulant ν.val.toMeasure (fun i σ => rawMagnetization a σ (f i).test)

end QFTModel.Ising3D.StatisticalMechanics
end
