module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! Common cutoff for dilation and conformal charges at separated points. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge

open QFTInfra.Foundation Filter
open scoped Topology

/-- The cutoff equals one near p and zero near each spectator. -/
def IsCutoff (χ : RealTest) (p : Point 2) {k m : ℕ}
    (x : Config 2 k) (y : Config 2 m) : Prop :=
  HasCompactSupport (χ : Point 2 → ℝ) ∧
    ((χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 1) ∧
    (∀ i, (χ : Point 2 → ℝ) =ᶠ[𝓝 (x i)] fun _ => 0) ∧
    (∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 0)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.DilationCharge
end
