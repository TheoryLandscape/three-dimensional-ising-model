module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition.Action
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.GaussRegion

/-! The stress flux around arbitrary local insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open ConformalCharge.Surface.Region
open scoped Classical

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Outward contraction of the Euclidean stress with the velocity and
the surface normal. Only the inserted stress has its Wick factors undone. -/
def flux (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ) {n : ℕ}
    (l : Fin n → Λ) (x : Config 2 n) (g : ConformalCharge.Generator)
    (u N : Point 2) : ℂ :=
  ∑ i, ∑ j, ((N i * ConformalCharge.velocity g u j : ℝ) : ℂ) *
    stressComponent K τ l x u i j

/-- Geometry of the region is tested against ordinary compact vector
fields. Every insertion lies off the boundary. The same slot readings
work for all regions. -/
def HasFluxLaw (Y : JointField 2 H Λ) (M : Set (Point 2) → VonNeumannAlgebra H)
    (τ : JointField.TensorLabel 2 Λ) (K : SeparatedKernel Λ) (δ : Response Λ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Λ), LocalLabels Y M l →
    ∀ x : Config 2 n, Function.Injective x → ∀ (g : ConformalCharge.Generator)
      (O : Set (Point 2)) (S : Measure (Point 2)) (N : Point 2 → Point 2),
      IsGaussRegion O S N → (∀ i, x i ∉ frontier O) →
      Integrable (fun u => flux K τ l x g u (N u)) S ∧
      -(∫ u, flux K τ l x g u (N u) ∂S) =
        ∑ i, if x i ∈ O then δ n l x i g else 0

/-- Choose the ten magnetic motions before introducing any other
joint field. The derivatives use these motions alone. The surface
identity compares them with the stress in that same theory. -/
def ActsOnLocalFields (J : JointField 2 H Label) (M : Set (Point 2) → VonNeumannAlgebra H)
    (Δ : ℝ) : Prop :=
  ∃ U : Fin 10 → ℝ → H →L[ℂ] H, IsGeometric J Δ U ∧
    ∀ (Λ : Type) (Y : JointField 2 H Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ)
      (V : JointDistribution 2 Λ), ExtendsStress J Y σ τ V →
      HasWordAction Y M U ∧
      ∃ (K : SeparatedKernel Λ) (δ : Response Λ), IsContinuation V K ∧
        HasGeometricResponse Y M U K δ ∧ HasFluxLaw Y M τ K δ

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
end
