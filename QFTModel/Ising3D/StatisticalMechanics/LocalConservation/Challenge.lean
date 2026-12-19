module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Definition

/-! Consequence of exact conditional conservation on the original grid. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

/-- If a finite-range divergence vanishes against every exterior pattern,
a velocity constant near each probe has zero conditional response. -/
theorem relative_translation_contact {β : ℝ} (hβ : 0 < β) {m : ℕ} {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J))
    {S V : Finset Site} {G : Reading} {v : Site → ℝ}
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    ∃ L : ℕ, Contact β L (response J G V v) := by
  sorry

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
