module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! The fixed nearest-neighbor bonds and face diagonals of the critical cubic
Ising model. The same two coefficients are used at every mesh and in every moment.
See the fixed template in the stress manuscript, unit (1) and mixed (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open scoped BigOperators Topology

/-- A real rank-two tensor in the coordinates of Euclidean three-space. -/
abbrev Tensor : Type := Matrix (Fin 3) (Fin 3) ℝ

/-- Full contraction, counting both off-diagonal entries. -/
def contract (A B : Tensor) : ℝ :=
  ∑ i, ∑ j, A i j * B i j

/-- The mean of the two bonds through a site in a coordinate direction. -/
def bond (σ : SpinConfiguration) (x : Site) (i : Fin 3) : ℝ :=
  spinValue σ x * (spinValue σ (x + Pi.single i 1) + spinValue σ (x - Pi.single i 1)) / 2

/-- The difference of the two diagonal spin products of an elementary square. -/
def faceDifference (σ : SpinConfiguration) (x : Site) (i j : Fin 3) : ℝ :=
  spinValue σ x * spinValue σ (x + Pi.single i 1 + Pi.single j 1) -
    spinValue σ (x + Pi.single i 1) * spinValue σ (x + Pi.single j 1)

/-- Average over the four squares in the coordinate plane incident to the site. -/
def faceAverage (σ : SpinConfiguration) (x : Site) (i j : Fin 3) : ℝ :=
  let F := fun y => faceDifference σ y i j
  let u : Site := Pi.single i 1
  let v : Site := Pi.single j 1
  (F x + F (x - u) + F (x - v) + F (x - u - v)) / 4

/-- The radius-one lattice tensor B. The two entries of ℓ calibrate the
diagonal and off-diagonal parts, respectively. -/
def latticeTensor (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site) : Tensor :=
  Matrix.of fun i j =>
    if i = j then -(bond σ x i - (∑ d, bond σ x d) / 3) / ℓ.1
    else -faceAverage σ x i j / ℓ.2

/-- Centering under the original critical state and the exact algebraic
symmetries of the fixed lattice observable. -/
def IsCenteredTemplate (ν : CriticalState) (ℓ : ℝ × ℝ) : Prop :=
  ∀ x : Site, (∀ i j, (∫ σ, latticeTensor ℓ σ x i j ∂ν.val.toMeasure) = 0) ∧
    ∀ σ, (latticeTensor ℓ σ x).IsSymm ∧ (latticeTensor ℓ σ x).trace = 0 ∧
      latticeTensor ℓ (fun y => !(σ y)) x = latticeTensor ℓ σ x

/-- A mixed lattice moment at specified sites, with one matrix to contract
each stress slot. The stress has dimension three. The magnetic unit is z(a). -/
def latticeMoment (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) {k m : ℕ} (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) : ℝ :=
  ∫ σ, (∏ i, contract (A i) (latticeTensor ℓ σ (p i)) / a ^ 3) *
    (∏ j, (z a : ℝ) * spinValue σ (q j)) ∂ν.val.toMeasure

/-- Nearest sites in the cubic lattice of mesh a, allowing either choice at ties. -/
def IsNearest {n : ℕ} (a : ℝ) (x : Config 2 n) (p : Fin n → Site) : Prop :=
  ∀ i d, |latticePoint a (p i) d - x i d| ≤ a / 2

/-- The lattice expectation with one tensor window and m magnetic tests.
The cell volume cancels the stress rescaling. Each test has compact support
when the limit is taken, so the sum over sites is finite at positive mesh. -/
def smearedMoment (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) {m : ℕ} (H : Point 2 → Tensor) (f : Fin m → RealTest) : ℝ :=
  ∑' x : Site, ∫ σ, contract (latticeTensor ℓ σ x) (H (latticePoint a x)) *
    (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
