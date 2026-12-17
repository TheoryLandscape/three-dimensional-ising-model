module

public import QFTInfra.Foundation.TestFunction
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Int.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The zero-field nearest-neighbor Ising ferromagnet on the cubic lattice.
The plus-boundary magnetization threshold fixes the inverse temperature. Free boxes at
that temperature determine the spin law used for both lattice and continuum observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D

open QFTInfra.Foundation Filter MeasureTheory
open scoped BigOperators Topology

/-! ## Spin system and critical state -/

/-- A site of the unit cubic lattice. -/
abbrev Site : Type := Fin 3 → ℤ

/-- The cube of radius r about the origin. -/
def box (r : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) r

/-- A spin configuration inside the box. -/
abbrev BoxConfig (r : ℕ) : Type := ↥(box r) → Bool

/-- A configuration of the infinite spin system. -/
abbrev SpinConfiguration : Type := Site → Bool

/-- Read the two spin values as real numbers. -/
def spinValue (σ : SpinConfiguration) (x : Site) : ℝ := if σ x then 1 else -1

/-- The two boundary conditions used to locate criticality and to sample spins. -/
inductive Boundary where
  | free
  | plus

/-- Exterior spins contribute zero to a free bond and one to a plus bond. -/
def localSpin {r : ℕ} (bc : Boundary) (σ : BoxConfig r) (x : Site) : ℝ :=
  if hx : x ∈ box r then (if σ ⟨x, hx⟩ then 1 else -1)
  else match bc with
    | .free => 0
    | .plus => 1

/-- Gibbs weight with unit coupling. Count interior and outgoing positive bonds once,
and add the exterior bonds through the three negative faces. -/
def weight {r : ℕ} (β : ℝ) (bc : Boundary) (σ : BoxConfig r) : ℝ :=
  Real.exp (β * ∑ x : ↥(box r), localSpin bc σ x * ∑ j : Fin 3,
    (localSpin bc σ (x.val + Pi.single j 1) +
      (if x.val - Pi.single j 1 ∈ box r then 0 else localSpin bc σ (x.val - Pi.single j 1))))

/-- Finite-volume expectation for either choice of boundary condition. -/
def boxExpectation (r : ℕ) (β : ℝ) (bc : Boundary) (f : BoxConfig r → ℝ) : ℝ :=
  (∑ σ, f σ * weight β bc σ) / ∑ σ : BoxConfig r, weight β bc σ

/-- The threshold for strictly positive infinite-volume plus-boundary magnetization. -/
def criticalBeta : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ m > (0 : ℝ),
    Tendsto (fun r => boxExpectation r β .plus (fun σ => localSpin .plus σ 0)) atTop (𝓝 m)}

open scoped Classical in
/-- Free-box probability of a finite spin pattern. Eventually the box contains every site
in the pattern. -/
def boxCylinderProbability (β : ℝ) (r : ℕ) (sites : Finset Site) (pattern : ↥sites → Bool) : ℝ :=
  boxExpectation r β .free fun σ =>
    if ∀ i : ↥sites, ∃ h : i.val ∈ box r, σ ⟨i.val, h⟩ = pattern i then 1 else 0

/-- Local weak limit of the free Gibbs measures, specified on all finite cylinders. -/
def IsFreeBoundaryState (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (sites : Finset Site) (pattern : ↥sites → Bool),
    Tendsto (fun r => boxCylinderProbability β r sites pattern) atTop
      (𝓝 ((ν.toMeasure {σ | ∀ i : ↥sites, σ i.val = pattern i}).toReal))

/-- The infinite-volume free state of the critical zero-field lattice model. -/
abbrev CriticalState : Type := {ν : ProbabilityMeasure SpinConfiguration // IsFreeBoundaryState criticalBeta ν}

/-! ## Magnetization field and variance normalization -/

/-- A real Schwartz test on Euclidean three-space. -/
abbrev RealTest : Type := SchwartzMap (Point 2) ℝ

/-- Real tempered distributions with the topology of uniform convergence on bounded sets. -/
abbrev TemperedField : Type := StrongDual ℝ RealTest

instance : MeasurableSpace TemperedField := borel TemperedField
instance : BorelSpace TemperedField := ⟨rfl⟩

/-- Probability laws on the strong Schwartz dual, with weak convergence of measures. -/
abbrev FieldLaw : Type := ProbabilityMeasure TemperedField

/-- Physical location of a lattice site at lattice spacing a. -/
def latticePoint (a : ℝ) (x : Site) : Point 2 := fun i => a * (x i : ℝ)

/-- One spin contributes its cell volume times a signed Dirac mass at its physical position. -/
def spinAtom (a : ℝ) (σ : SpinConfiguration) (x : Site) : TemperedField :=
  (a ^ 3 * spinValue σ x) •
    (BoundedContinuousFunction.evalCLM ℝ (latticePoint a x)).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ (Point 2) ℝ)

/-- The unnormalized magnetization as a distribution-valued lattice sum. -/
def rawMagnetization (a : ℝ) (σ : SpinConfiguration) : TemperedField :=
  ∑' x, spinAtom a σ x

/-- A positive deterministic normalization factor at a given lattice spacing. -/
abbrev NormalizationFactor : Type := {c : ℝ // 0 < c}

/-- The lattice sum converges to its stated value and defines a measurable random distribution. -/
def IsMagnetizationAtMesh (a : ℝ) : Prop :=
  (∀ σ, HasSum (spinAtom a σ) (rawMagnetization a σ)) ∧ Measurable (rawMagnetization a)

/-- The law of the magnetization field multiplied by the normalization factor c. -/
def rescaledFieldLaw (ν : ProbabilityMeasure SpinConfiguration) (a : ℝ) (c : NormalizationFactor) : FieldLaw :=
  ν.map (fun σ => (c : ℝ) • rawMagnetization a σ)

/-- Multiplying the measurable lattice magnetization by a deterministic normalization factor is measurable. -/
theorem IsMagnetizationAtMesh.measurable_smul {a : ℝ} (h : IsMagnetizationAtMesh a) (c : NormalizationFactor) :
    Measurable (fun σ => (c : ℝ) • rawMagnetization a σ) :=
  (continuous_const_smul (c : ℝ)).measurable.comp h.2

/-- A nonnegative, nonzero Schwartz test function for variance normalization. -/
structure NormalizationTest where
  /-- Reference smearing at which the rescaled magnetization has unit variance. -/
  test : RealTest
  nonnegative : ∀ x, 0 ≤ test x
  nonzero : test ≠ 0

/-- A smooth bump equal to one at the origin supplies a normalization test function. -/
instance : Nonempty NormalizationTest := by
  let b : ContDiffBump (0 : Point 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.nonneg', ?_⟩⟩
  intro h
  have hz := congrArg (fun f : RealTest => f 0) h
  change b 0 = 0 at hz
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  exact zero_ne_one (hz.symm.trans hb)

/-- Root mean square of the magnetization smeared with p, equal to its standard
deviation in the zero-field free state. -/
def normalization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (a : ℝ) : ℝ :=
  Real.sqrt (∫ σ, (rawMagnetization a σ p.test) ^ 2 ∂ν.toMeasure)

/-- The magnetization divided by the standard deviation of its evaluation at p.
For sufficiently small positive lattice spacings the normalization is strictly positive. -/
def normalizedMagnetization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (a : ℝ) (σ : SpinConfiguration) : TemperedField :=
  (normalization ν p a)⁻¹ • rawMagnetization a σ

/-- Changing the test function rescales every field configuration at the same lattice spacing by one constant. -/
theorem normalizedMagnetization_change_test (ν : ProbabilityMeasure SpinConfiguration)
    (p q : NormalizationTest) (a : ℝ) (σ : SpinConfiguration)
    (hp : 0 < normalization ν p a) (hq : 0 < normalization ν q a) :
    normalizedMagnetization ν q a σ =
      (normalization ν p a / normalization ν q a) • normalizedMagnetization ν p a σ := by
  unfold normalizedMagnetization
  rw [smul_smul]
  congr 1
  field_simp

/-- The probability law induced by the canonical normalized magnetization at a given lattice spacing. -/
def normalizedFieldLaw (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest) (a : ℝ) : FieldLaw :=
  ν.map (normalizedMagnetization ν p a)

/-- The field is centered and its evaluation at p has unit variance. -/
def IsVarianceNormalized (p : NormalizationTest) (μ : FieldLaw) : Prop :=
  (∀ f : RealTest, Integrable (fun ω : TemperedField => ω f) μ.toMeasure ∧
    (∫ ω, ω f ∂μ.toMeasure) = 0) ∧
  Integrable (fun ω : TemperedField => (ω p.test) ^ 2) μ.toMeasure ∧
  (∫ ω, (ω p.test) ^ 2 ∂μ.toMeasure) = 1

/-! ## Fourth cumulant of centered observables -/

/-- The sum over the three pairings of four labels. Each pair retains its original order,
as required for ordered Wightman functions. -/
def wickSum {K : Type*} [CommSemiring K] (C : Fin 4 → Fin 4 → K) : K :=
  C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2

/-- Joint fourth cumulant of four centered real observables. The spin-flip
symmetry centers the lattice observables, and the limiting law is centered explicitly. -/
def centeredFourthCumulant {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (X : Fin 4 → Ω → ℝ) : ℝ :=
  (∫ ω, ∏ i, X i ω ∂ρ) - wickSum (fun i j => ∫ ω, X i ω * X j ω ∂ρ)

end QFTModel.Ising3D
end
