module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! A magnetic pair at full separation r, in a fixed mixed background. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair

open QFTInfra.Foundation

/-- Insert the two spins at the ends of the segment of length r centered
at p in the unit direction e. The magnetic two-point coefficient is one. -/
def normalizedPair (Δ : ℝ) (K : MixedKernel) {k m : ℕ}
    (x : Config 2 k) (y : Config 2 m) (A : Fin k → Tensor)
    (p e : Point 2) (r : ℝ) : ℝ :=
  r ^ (2 * Δ) * K k (m + 2) x
    (Fin.cons (p + (r / 2) • e) (Fin.cons (p - (r / 2) • e) y)) A

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair
end
