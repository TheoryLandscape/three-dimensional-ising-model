module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Definition

/-! Coordinates relative to the unit real-scalar and Majorana
three-point structures, specified by two numerical axial columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum

/-- The entries of d are in real-scalar and Majorana order. The second
readout is twice the transverse coefficient in the axial tensor form. -/
def HasCoordinates (K : Kernel) (d : ℝ × ℝ) : Prop :=
  -32 * axial K longitudinal longitudinal longitudinal = 675 * d.1 + 540 * d.2 ∧
  -32 * axial K transverse longitudinal transverse = 126 * d.1 + 144 * d.2

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.WardSum
end
