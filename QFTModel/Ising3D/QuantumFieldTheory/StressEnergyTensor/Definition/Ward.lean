module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! Single stress insertions with magnetic contacts. In the convention of
the stress manuscript (W), the trace vanishes even on the magnetic diagonals.
The separated restriction and the lattice limit use exactly this insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open scoped ContDiff
open scoped BigOperators Topology

/-- The separated products and the one-stress functional on product tests.
Their agreement on separated tests is required in AgreesAtSeparation. -/
structure StressInsertion where
  /-- Kernels at any finite number of distinct stress and magnetic points. -/
  kernel : MixedKernel
  /-- One tensor window and any finite number of magnetic test functions. -/
  smeared : (m : ℕ) → (Point 2 → Tensor) → (Fin m → RealTest) → ℝ

/-- A smooth compactly supported symmetric matrix window, including trace tests. -/
def IsTensorTest (H : Point 2 → Tensor) : Prop :=
  HasCompactSupport H ∧ (∀ x, (H x).IsSymm) ∧
    ∀ i j, ContDiff ℝ ∞ (fun x => H x i j)

/-- Real smooth tests of compact support, expressed in the same Schwartz
space as the magnetization field. Their supports may overlap. -/
def IsCompactFamily {m : ℕ} (f : Fin m → RealTest) : Prop :=
  ∀ i, HasCompactSupport (f i : Point 2 → ℝ)

/-- The mixed limit with one tensor test, including magnetic contacts. -/
def HasSmearedLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H →
      Tendsto (fun a => smearedMoment ν z ℓ a H f) (𝓝[>] 0) (𝓝 (T.smeared m H f))

/-- The one-stress functional integrates the same kernel as the point
limits whenever the product of the test supports avoids all collisions. -/
def AgreesAtSeparation (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H →
      (∀ x ∈ tsupport H, ∀ y : Config 2 m,
        (∀ i, y i ∈ tsupport (f i : Point 2 → ℝ)) → IsSeparated ![x] y) →
      let integrand := fun p : Point 2 × Config 2 m =>
        T.kernel 1 m ![p.1] p.2 ![H p.1] * ∏ i, f i (p.2 i)
      Integrable integrand volume ∧ T.smeared m H f = ∫ p, integrand p

/-- The trace pairing is zero also for tests meeting magnetic insertions. -/
def IsTracelessWithContacts (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ ρ : RealTest, HasCompactSupport (ρ : Point 2 → ℝ) →
      T.smeared m (fun x => ρ x • (1 : Tensor)) f = 0

/-- Coordinate derivative in the real Schwartz space. -/
def partialTest (i : Fin 3) (f : RealTest) : RealTest :=
  SchwartzMap.evalCLM ℝ (Point 2) ℝ (Pi.single i 1) (SchwartzMap.fderivCLM ℝ (Point 2) ℝ f)

/-- Symmetric derivative e(v) of a velocity with three test components. -/
def strain (v : Fin 3 → RealTest) (x : Point 2) : Tensor :=
  Matrix.of fun i j => (partialTest i (v j) x + partialTest j (v i) x) / 2

/-- Divergence of a test vector field. -/
def divergence (v : Fin 3 → RealTest) : RealTest :=
  ∑ i, partialTest i (v i)

/-- The infinitesimal change of one magnetic test is
−div(v f) + (Δ / 3) (div v) f. Schwartz multipliers act pointwise. -/
def wardTest (Δ : ℝ) (v : Fin 3 → RealTest) (f : RealTest) : RealTest :=
  -divergence (fun i => SchwartzMap.smulLeftCLM ℝ (v i) f) +
    (Δ / 3) • SchwartzMap.smulLeftCLM ℝ (divergence v) f

/-- The all-orders Ward identity (W). The sum replaces one magnetic slot
at a time, with unit translation charge and unrestricted divergence. -/
def HasWardIdentity (μ : FieldLaw) (Δ : ℝ) (T : StressInsertion) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ v : Fin 3 → RealTest, IsCompactFamily v →
      T.smeared m (strain v) f =
        ∑ i, mixedMoment μ (Function.update f i (wardTest Δ v (f i)))

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
