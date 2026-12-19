module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling.Definition

/-! Exact lattice conservation and relative translation at criticality. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling

open Filter MeasureTheory
open scoped Topology

/-- Arbitrary rescaling cannot restore a relative translation charge
when the conditional conservation law holds on every fine grid. -/
theorem eventually_relative_translation (ν : CriticalState)
    {m : ℝ → ℕ} {J : ℝ → Fin 3 → Reading} {S V : ℝ → Finset Site}
    {G : ℝ → Reading} {v : ℝ → Site → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hm : Tendsto (fun a => a * (m a : ℝ)) (𝓝[>] 0) (𝓝 0))
    (h : ∀ᶠ a in 𝓝[>] (0 : ℝ), (∀ i, Reads (box (m a)) (J a i)) ∧
      Contact criticalBeta (m a) (divergence (J a)) ∧ Reads (S a) (G a) ∧
      (∀ p, p ∉ V a → v a p = 0) ∧ PhysicalFlat δ a (S a) (v a)) (c : ℝ → ℝ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c a * (∫ σ, response (J a) (G a) (V a) (v a) σ ∂ν.val.toMeasure) = 0 := by
  sorry

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Scaling
