module

public import QFTModel.Ising3D.Definition
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Logic.Function.DependsOn

/-! Translation invariance and the zero-field Gibbs specification on the cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics

open MeasureTheory

/-- The spin law is invariant under every lattice translation. -/
def IsTranslationInvariant (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ a : Site, MeasurePreserving (fun σ : SpinConfiguration => fun x => σ (a + x))
    ν.toMeasure ν.toMeasure

/-- A bond is indexed by its starting point and positive coordinate direction.
Take the union of the bonds starting and ending in `Λ` to count each one once. -/
def incidentBonds (Λ : Finset Site) : Finset (Site × Fin 3) :=
  let B := Λ ×ˢ (Finset.univ : Finset (Fin 3))
  B ∪ B.image (fun e => (e.1 - Pi.single e.2 1, e.2))

/-- Boltzmann weight for a finite region with the exterior spins retained. -/
def gibbsWeight (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration) : ℝ :=
  Real.exp (β * ∑ e ∈ incidentBonds Λ, spinValue σ e.1 * spinValue σ (e.1 + Pi.single e.2 1))

/-- Replace the spins of `σ` in `Λ` by the specified finite pattern. -/
def fillRegion (Λ : Finset Site) (σ : SpinConfiguration) (η : ↥Λ → Bool) : SpinConfiguration :=
  fun x => if hx : x ∈ Λ then η ⟨x, hx⟩ else σ x

/-- Resample all spins in `Λ` with the exterior of `σ` held fixed. -/
def gibbsAverage (β : ℝ) (Λ : Finset Site) (F : SpinConfiguration → ℝ)
    (σ : SpinConfiguration) : ℝ :=
  let fill := fillRegion Λ σ
  (∑ η : ↥Λ → Bool, F (fill η) * gibbsWeight β Λ (fill η)) /
    ∑ η : ↥Λ → Bool, gibbsWeight β Λ (fill η)

/-- The Dobrushin–Lanford–Ruelle equations for every finite region. A local
test can depend on spins both inside and outside the region being resampled. -/
def IsGibbsState (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (Λ S : Finset Site) (F : SpinConfiguration → ℝ), DependsOn F (S : Set Site) →
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, gibbsAverage β Λ F σ ∂ν.toMeasure

end QFTModel.Ising3D.StatisticalMechanics
end
