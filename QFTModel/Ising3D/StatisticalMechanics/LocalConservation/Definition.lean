module

public import QFTModel.Ising3D.Definition

/-! # Local currents and the finite-volume contact test

The three axes have unit coupling. The conditional numerator is written
with all positive bonds starting in a one-site enlargement of the box.
This counts every incident bond once. Extra exterior factors are constant
when the interior is filled and do not affect vanishing.
-/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

/-- A real observable of the entire spin configuration. -/
abbrev Reading : Type := SpinConfiguration → ℝ

/-- Unit lattice step in the selected direction. -/
def axis (i : Fin 3) : Site := Pi.single i 1

/-- No dependence outside the specified set. -/
def Reads (S : Finset Site) (F : Reading) : Prop :=
  ∀ σ τ, (∀ p ∈ S, σ p = τ p) → F σ = F τ

/-- Evaluate an observable in the coordinates centered at a site. -/
def translate (p : Site) (F : Reading) : Reading :=
  fun σ => F (fun x => σ (p + x))

/-- Sum of the three forward differences. -/
def divergence (J : Fin 3 → Reading) : Reading :=
  fun σ => ∑ i, (translate (axis i) (J i) σ - J i σ)

/-- Replace the spins inside the box, retaining the exterior pattern. -/
def fill (m : ℕ) (σ : SpinConfiguration) (η : BoxConfig m) : SpinConfiguration :=
  fun p => if hp : p ∈ box m then η ⟨p, hp⟩ else σ p

/-- Gibbs weight for a filling, up to a factor fixed by the exterior. -/
def blockWeight (β : ℝ) (m : ℕ) (σ : SpinConfiguration) : ℝ :=
  Real.exp (β * ∑ p ∈ box (m + 1), spinValue σ p * ∑ i : Fin 3, spinValue σ (p + axis i))

/-- Vanishing of the conditional numerator for every exterior pattern. -/
def Contact (β : ℝ) (m : ℕ) (F : Reading) : Prop :=
  ∀ σ : SpinConfiguration, ∑ η : BoxConfig m, F (fill m σ η) * blockWeight β m (fill m σ η) = 0

/-- Radius of the constant-velocity neighborhood of each probe. -/
def margin (m : ℕ) : ℕ := 8 * (m + 1)

/-- The velocity is constant around each probe site. Different disjoint
neighbourhoods may carry different values. -/
def Flat (r : ℕ) (S : Finset Site) (v : Site → ℝ) : Prop :=
  ∀ p ∈ S, ∀ z ∈ box r, v (p + z) = v p

/-- The finite weighted Ward insertion against an arbitrary local probe. -/
def response (J : Fin 3 → Reading) (G : Reading) (V : Finset Site) (v : Site → ℝ) : Reading :=
  fun σ => G σ * ∑ p ∈ V, v p * translate p (divergence J) σ

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
end
