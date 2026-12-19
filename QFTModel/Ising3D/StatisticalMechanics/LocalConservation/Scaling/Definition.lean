module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Definition

/-! A velocity that is separately constant near each probe in physical units. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

/-- A common positive physical radius, with independent constants for
well-separated parts of the support. -/
def PhysicalFlat (δ a : ℝ) (S : Finset Site) (v : Site → ℝ) : Prop :=
  ∀ p ∈ S, ∀ y, dist (latticePoint a y) (latticePoint a p) ≤ δ → v y = v p

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling
end
