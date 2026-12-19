module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Geometry of a bounded open region for the Euclidean flux law. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region

open Filter MeasureTheory QFTInfra.Foundation

/-- Coordinate divergence of an ordinary vector field. -/
def divField (F : Point 2 → Point 2) (u : Point 2) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ (fun z => F z i) u (Pi.single i 1)

/-- The geometric divergence theorem for compactly supported C¹ vector
fields specifies the outward orientation without referring to any stress. -/
structure IsGaussRegion (U : Set (Point 2)) (S : Measure (Point 2))
    (N : Point 2 → Point 2) : Prop where
  /-- The interior is open. -/
  isOpen : IsOpen U
  /-- The region has compact closure. -/
  compact : IsCompact (closure U)
  /-- The boundary has finite area. -/
  finite : IsFiniteMeasure S
  /-- The surface measure is concentrated on the boundary. -/
  boundary : ∀ᵐ u ∂S, u ∈ frontier U
  /-- The normal is measurable for the completed boundary measure. -/
  measurable : AEStronglyMeasurable N S
  /-- The normal has Euclidean length one. -/
  unit : ∀ᵐ u ∂S, radius (N u) = 1
  /-- Classical Gauss–Green identity for smooth enough vector fields. -/
  gauss : ∀ F : Point 2 → Point 2, ContDiff ℝ 1 F → HasCompactSupport F →
    (∫ u in U, divField F u) = ∫ u, F u ⬝ᵥ N u ∂S

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Surface.Region
end
