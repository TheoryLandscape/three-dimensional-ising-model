module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! Stress normalization in equations (14) and (15) of the stress
manuscript. The magnetic two-point coefficient is one. The stress
normalization uses its translation charge, leaving C_T as a positive datum. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open scoped BigOperators Topology

/-- The ordinary stress two-point function (T), also along moving lattice
sites with a nonzero limiting displacement. Its value is the same kernel
used in every mixed moment. -/
def HasStressTwoPoint (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (C : ℝ) (K : MixedKernel) : Prop :=
  ∀ (y : Point 2), y ≠ 0 → ∀ A B : Tensor, A.IsSymm → A.trace = 0 → B.IsSymm → B.trace = 0 →
    K 2 0 ![0, y] Fin.elim0 ![A, B] =
      C / radius y ^ 6 * contract A (transform (inversionMatrix y) B) ∧
    ∀ p : ℝ → Site, Tendsto (fun a => latticePoint a (p a)) (𝓝[>] 0) (𝓝 y) →
      Tendsto (fun a => latticeMoment ν z ℓ a ![0, p a] Fin.elim0 ![A, B])
        (𝓝[>] 0) (𝓝 (K 2 0 ![0, y] Fin.elim0 ![A, B]))

/-- The traceless part of the orthogonal projection onto the direction
between the two inverted magnetic positions relative to the stress point. -/
def threePointTensor (u x y : Point 2) : Tensor :=
  let V := (radius (x - u) ^ 2)⁻¹ • (x - u) - (radius (y - u) ^ 2)⁻¹ • (y - u)
  (radius V ^ 2)⁻¹ • Matrix.vecMulVec V V - (1 / 3 : ℝ) • (1 : Tensor)

/-- The stress-magnetization-magnetization function (15) for unit
magnetic two-point coefficient and unit translation charge. -/
def HasMagneticThreePoint (Δ : ℝ) (K : MixedKernel) : Prop :=
  ∀ (u x y : Point 2), u ≠ x → u ≠ y → x ≠ y → ∀ A : Tensor,
    K 1 2 ![u] ![x, y] ![A] =
      -(3 * Δ) / (8 * Real.pi) *
        (radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)) *
        contract A (threePointTensor u x y)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
