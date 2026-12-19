module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Cutoff
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.ConformalMotion

/-! A localized conformal variation in a separated magnetic and stress product. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge

open QFTInfra.Foundation Matrix

/-- The local charge integrand for a separated mixed product. -/
def integrand (K : MixedKernel) {k m : ℕ} (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) (u : Point 2) : ℝ :=
  K (k + 1) m (Fin.cons u x) y (Fin.cons (strainWindow g χ u) A)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge
end
