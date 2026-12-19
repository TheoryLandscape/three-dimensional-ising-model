module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.ConformalMotion
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The geometric side of the Ward identity

The ten one-parameter groups are calibrated on magnetic words alone.
A Euclidean generator is Wick rotated after the origin of its time
coordinate has been moved to the chosen cut.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- A covariant component for the time-positive form used in the
special conformal basis. -/
def pairing (i : Fin 3) (x : Point 2) : ℝ := if i = 0 then x 0 else -x i

/-- The three real special conformal vector fields. -/
def special (i : Fin 3) (x : Point 2) : Point 2 :=
  (2 * pairing i x) • x - (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2) • (Pi.single i 1 : Point 2)

/-- Translations, boosts, spatial rotation, dilation and the three
special conformal directions, in that order. -/
def velocity (k : Fin 10) (x : Point 2) : Point 2 :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![x 1,x 0,0], ![x 2,0,x 0], ![0,x 2,-x 1],
    x, special 0 x, special 1 x, special 2 x] k

/-- One third of the spacetime divergence. -/
def weight (k : Fin 10) (x : Point 2) : ℝ :=
  ![0,0,0,0,0,0,1,2*x 0,-2*x 1,-2*x 2] k

/-- Coefficients of the Wick-rotated vector field in coordinates
whose zero time is the Euclidean cut at a. No complex flow is required. -/
def coefficient (g : ConformalCharge.Generator) (a : ℝ) : Fin 10 → ℂ :=
  let p : Point 2 := ![a,0,0]
  let b := ConformalCharge.velocity g p
  let R := ConformalCharge.rotation g p
  ![Complex.I * b 0, b 1, b 2, Complex.I * R 0 1, Complex.I * R 0 2, R 1 2,
    ConformalCharge.dilation g p, -Complex.I * g.c 0, -(g.c 1 : ℂ), -(g.c 2 : ℂ)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strongly continuous one-parameter unitary group on the given space. -/
structure IsUnitaryGroup (U : ℝ → H →L[ℂ] H) : Prop where
  unitary_left : ∀ t, (U t).adjoint.comp (U t) = 1
  unitary_right : ∀ t, (U t).comp (U t).adjoint = 1
  zero : U 0 = 1
  add : ∀ s t, U (s + t) = (U s).comp (U t)
  continuous : ∀ x : H, Continuous (fun t => U t x)

/-- The geometric action is defined without a charge or any inserted
stress. Each derivative is a Hilbert-space derivative at zero. -/
structure IsGeometric (J : JointField 2 H Label) (Δ : ℝ)
    (U : Fin 10 → ℝ → H →L[ℂ] H) : Prop where
  group : ∀ k, IsUnitaryGroup (U k)
  vacuum : ∀ k t, U k t J.vacuum.val = J.vacuum.val
  magnetic : ∀ (k : Fin 10) (n : ℕ) (f : Fin n → RealTest),
    (∀ i, HasCompactSupport ⇑(f i)) →
    ∃ d : Fin n → RealTest,
      (∀ i x, d i x = (Δ - 3) * weight k x * f i x - fderiv ℝ (f i) x (velocity k x)) ∧
      HasDerivAt (fun t => U k t (J.scalarVector none (List.ofFn f)))
        (∑ i, J.scalarVector none (List.ofFn (Function.update f i (d i)))) 0

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
end
