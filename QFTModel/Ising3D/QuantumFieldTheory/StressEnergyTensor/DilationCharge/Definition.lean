module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Cutoff

/-! Smooth cutoffs for the dilation charge. The derivative of the cutoff
keeps the stress test away from the marked point and all spectators. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge

open QFTInfra.Foundation Filter
open scoped Topology

/-- The symmetric derivative of χ(u)(u-p) with the pure trace χ(u)I
removed. The omitted part pairs to zero with the traceless stress. -/
def strainWindow (χ : RealTest) (p u : Point 2) : Tensor :=
  Matrix.of fun i j =>
    ((u i - p i) * partialTest j χ u + (u j - p j) * partialTest i χ u) / 2

/-- Insert the stress paired with the cutoff derivative. The marked
point belongs to x or y, whereas IsCutoff uses only the spectators. -/
def integrand (K : MixedKernel) {k m : ℕ} (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (χ : RealTest) (p u : Point 2) : ℝ :=
  K (k + 1) m (Fin.cons u x) y (Fin.cons (strainWindow χ p u) A)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
end
