module

public import QFTModel.Ising3D.Definition
public import QFTInfra.OsterwalderSchraderAxiom.LinearGrowth
public import QFTInfra.WickRotationReconstruction.Definition
public import QFTInfra.WightmanAxiom.LinearGrowth
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! Scaling limits of the critical magnetization field and their Wightman reconstruction.
The Euclidean and relativistic conditions refer to the same limiting field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory

open QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom Filter MeasureTheory
open QFTInfra.WickRotationReconstruction (IsWickPair)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped BigOperators Topology

/-! ## Convergence of field laws and moments -/

/-- A sequence of positive lattice spacings tending to zero, with no monotonicity assumption. -/
def IsVanishingMesh (a : ℕ → ℝ) : Prop :=
  (∀ j, 0 < a j) ∧ Tendsto a atTop (𝓝 0)

/-- The normalized field laws converge weakly to μ on the strong Schwartz dual
along the specified sequence of lattice spacings. -/
def IsSubsequentialScalingLimit (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw) : Prop :=
  IsVanishingMesh a ∧ Tendsto (normalizedFieldLaw ν p ∘ a) atTop (𝓝 μ)

/-- A mixed moment of the smeared fields. -/
def mixedMoment (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  ∫ ω, ∏ i, ω (f i) ∂μ.toMeasure

/-- Every mixed moment exists and converges along the given sequence to the moment of μ. -/
def MixedMomentsConverge (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (a : ℕ → ℝ) (μ : FieldLaw) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure ∧
    (∀ j, Integrable (fun ω : TemperedField => ∏ i, ω (f i)) (normalizedFieldLaw ν p (a j)).toMeasure) ∧
    Tendsto (fun j => mixedMoment (normalizedFieldLaw ν p (a j)) f) atTop (𝓝 (mixedMoment μ f))

/-- Weak convergence of the magnetization law as the positive lattice spacing tends to zero. -/
def IsFullScalingLimit (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (μ : FieldLaw) : Prop :=
  Tendsto (normalizedFieldLaw ν p) (𝓝[>] 0) (𝓝 μ)

/-- A full limit is attained along every sequence of lattice spacings tending to zero. -/
theorem IsFullScalingLimit.isSubsequentialScalingLimit {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationTest}
    {μ : FieldLaw} {a : ℕ → ℝ} (h : IsFullScalingLimit ν p μ) (ha : IsVanishingMesh a) :
    IsSubsequentialScalingLimit ν p a μ := by
  exact ⟨ha, h.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ha.2, Eventually.of_forall ha.1⟩)⟩

/-- Relative sequential compactness and agreement of subsequential limits give a full limit. -/
theorem exists_full_limit_of_compactness_of_unique
    (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (compactness : ∀ a : ℕ → ℝ, IsVanishingMesh a →
      ∃ (k : ℕ → ℕ) (μ : FieldLaw), StrictMono k ∧ IsSubsequentialScalingLimit ν p (a ∘ k) μ)
    (uniqueness : ∀ (a b : ℕ → ℝ) (μ η : FieldLaw),
      IsSubsequentialScalingLimit ν p a μ → IsSubsequentialScalingLimit ν p b η → μ = η) :
    ∃ μ : FieldLaw, IsFullScalingLimit ν p μ := by
  obtain ⟨b, _, hbpos, hbzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨j, μ, _, hμ⟩ := compactness b ⟨hbpos, hbzero⟩
  refine ⟨μ, ?_⟩
  by_contra h
  obtain ⟨U, hU, hbad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨a, ha, havoids⟩ := exists_seq_forall_of_frequently (hbad.and_eventually hpos)
  have hmesh : IsVanishingMesh a := ⟨fun n => (havoids n).2, ha.mono_right nhdsWithin_le_nhds⟩
  obtain ⟨k, η, _, hη⟩ := compactness a hmesh
  obtain rfl := uniqueness (a ∘ k) (b ∘ j) η μ hη hμ
  obtain ⟨n, hn⟩ := (hη.2.eventually_mem hU).exists
  exact (havoids (k n)).1 hn

/-- Weak convergence in law, with a measurable magnetization field for all
sufficiently small lattice spacings along the filter. -/
def IsWeakFieldLimit {ι : Type*} (ν : CriticalState) (l : Filter ι) (a : ι → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) : Prop :=
  (∀ᶠ i in l, IsMagnetizationAtMesh (a i)) ∧
    Tendsto (fun i => rescaledFieldLaw ν (a i) (z (a i))) l (𝓝 μ)

/-- Convergence in law and in all mixed moments of the smeared field along the same filter. -/
def IsFieldLimit {ι : Type*} (ν : CriticalState) (l : Filter ι) (a : ι → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) : Prop :=
  IsWeakFieldLimit ν l a z μ ∧ ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ j, ω (f j)) μ.toMeasure ∧
    (∀ᶠ i in l, Integrable (fun ω : TemperedField => ∏ j, ω (f j))
      (rescaledFieldLaw ν (a i) (z (a i))).toMeasure) ∧
    Tendsto (fun i => mixedMoment (rescaledFieldLaw ν (a i) (z (a i))) f) l (𝓝 (mixedMoment μ f))

/-- Weak convergence along some sequence of lattice spacings for some positive normalization. -/
def IsWeakSubsequentialLimit (ν : CriticalState) (μ : FieldLaw) : Prop :=
  ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor), IsVanishingMesh a ∧ IsWeakFieldLimit ν atTop a z μ

/-- The magnetization field is nonzero with positive probability under this law. -/
def IsNonzeroLaw (μ : FieldLaw) : Prop :=
  μ.toMeasure ≠ Measure.dirac (0 : TemperedField)

/-- The second law is obtained from the first by multiplying the field by a positive constant. -/
def EqualUpToRescaling (μ η : FieldLaw) : Prop :=
  ∃ c : NormalizationFactor, η = μ.map (fun ω : TemperedField => (c : ℝ) • ω)

/-! ## Euclidean field and Schwinger distributions -/

/-- Complex tempered distributions on all joint configurations of the insertions. -/
abbrev MomentDistribution : Type := (n : ℕ) → Test 2 n →L[ℂ] ℂ

/-- Evaluating the distributions on product tests gives the finite mixed moments of μ. -/
def RepresentsFieldMoments (μ : FieldLaw) (M : MomentDistribution) : Prop :=
  ∀ (n : ℕ) (f : Fin n → RealTest),
    Integrable (fun ω : TemperedField => ∏ i, ω (f i)) μ.toMeasure ∧
    ∃ tensor : Test 2 n, (∀ x, tensor x = (∏ i, f i (x i) : ℝ)) ∧
      M n tensor = (mixedMoment μ f : ℂ)

/-- All Euclidean motions preserve the moments, including at coincident insertions. -/
def IsEuclideanInvariant (M : MomentDistribution) : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2), Q.transpose * Q = 1 →
    ∀ f g : Test 2 n, (∀ x, g x = f (fun i => Q.mulVec (x i) + v)) → M n g = M n f

/-- Precompose a real Schwartz test with reflection through the time-zero plane. -/
def reflectTest (f : RealTest) : RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.piCongrRight (fun i : Fin 3 =>
      if i = 0 then ContinuousLinearEquiv.neg ℝ (M := ℝ)
      else ContinuousLinearEquiv.refl ℝ ℝ)) f

@[simp] theorem reflectTest_apply (f : RealTest) (x : Point 2) :
    reflectTest f x = f (timeReflection 2 x) := by
  unfold reflectTest
  apply congrArg (fun y : Point 2 => f y)
  funext i
  by_cases hi : i = 0 <;> simp [timeReflection, hi]

/-- The full moments of μ restrict to this particular normalized Schwinger family.
The test classes and the growth estimate are those of the forward OS II theorem. -/
def IsSchwingerFamilyOf (μ : FieldLaw) (E : OS 2 E2.InteriorPositiveTime E4.Schwartz) : Prop :=
  ∃ M : MomentDistribution,
    RepresentsFieldMoments μ M ∧ IsEuclideanInvariant M ∧
    (∀ n (f : ZeroTest 2 n), E.S n f = M n f.val) ∧
    OriginalGrowth E.S

/-- The law has Euclidean moments satisfying the OS II reconstruction hypotheses. -/
def HasOSMoments (μ : FieldLaw) : Prop :=
  ∃ E, IsSchwingerFamilyOf μ E

/-- Some compactly supported positive-time test yields a nonzero one-field OS vector. -/
def HasPositiveReflectedPairing (μ : FieldLaw) : Prop :=
  ∃ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) ∧
    tsupport (f : Point 2 → ℝ) ⊆ {x | 0 < x 0} ∧
    0 < ∫ ω : TemperedField, ω (reflectTest f) * ω f ∂μ.toMeasure

/-- A continuum magnetization field attained along one subsequence in law and moments.
Its centered moments satisfy OS reconstruction and have a positive one-field OS norm. -/
def IsEuclideanScalingLimit (ν : CriticalState) (μ : FieldLaw) : Prop :=
  (∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor), IsVanishingMesh a ∧ IsFieldLimit ν atTop a z μ) ∧
    (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
    HasOSMoments μ ∧ HasPositiveReflectedPairing μ

/-- Real functions representing the magnetization field correlations at distinct insertion points.
Their values at collisions are unrestricted. -/
abbrev CorrelationKernel : Type := (n : ℕ) → Config 2 n → ℝ

open scoped ContDiff in
/-- Off the coincidence diagonals, the moment distributions of μ have smooth densities K. -/
def RepresentsSeparatedMoments (μ : FieldLaw) (K : CorrelationKernel) : Prop :=
  ∃ M : MomentDistribution, RepresentsFieldMoments μ M ∧
    ∀ n : ℕ, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x} ∧
      ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
        Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
        let integrand := fun x => (K n x : ℂ) * f x
        Integrable integrand volume ∧ M n f = ∫ x, integrand x

/-! ## Wightman reconstruction -/

/-- The Schwinger distributions of μ determine the Wightman distributions of R
uniquely by Wick rotation. The field is centered and its two-point function is nonzero. -/
def IsWightmanReconstruction (μ : FieldLaw) (R : WightmanFamily 2) : Prop :=
  HasPositiveReflectedPairing μ ∧
  ∃ E : OS 2 E2.InteriorPositiveTime E4.Schwartz,
    IsSchwingerFamilyOf μ E ∧ IsWickPair E.S R.W ∧
    QFTInfra.WightmanAxiom.LinearGrowth R.W ∧
    (∀ V : NPointFamily 2, IsWickPair E.S V → V = R.W) ∧
    R.W 1 = 0 ∧ R.W 2 ≠ 0

/-- Convergence in law and in all mixed moments along the same sequence,
with a nonzero Wightman reconstruction of the limiting Euclidean field. -/
def IsQFTLimit (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (R : WightmanFamily 2) : Prop :=
  IsSubsequentialScalingLimit ν p a μ ∧
    (∀ᶠ j in atTop, IsMagnetizationAtMesh (a j) ∧ 0 < normalization ν p (a j)) ∧
    MixedMomentsConverge ν p a μ ∧ IsVarianceNormalized p μ ∧ IsWightmanReconstruction μ R

/-- A subsequential QFT limit with an arbitrary positive deterministic normalization. -/
def IsSubsequentialQFTLimit (ν : CriticalState) (μ : FieldLaw) : Prop :=
  (∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor), IsVanishingMesh a ∧ IsFieldLimit ν atTop a z μ) ∧
    (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
    ∃ R, IsWightmanReconstruction μ R

/-! ## Non-Gaussianity -/

/-- The connected correlation of smeared fields, given by moment–cumulant inversion
over partitions of the insertion labels, with zeroth cumulant zero. -/
def connectedMoment (μ : FieldLaw) {n : ℕ} (f : Fin n → RealTest) : ℝ :=
  if n = 0 then 0 else
    ∑ π : Finpartition (Finset.univ : Finset (Fin n)),
      (-1 : ℝ) ^ (π.parts.card - 1) * ((π.parts.card - 1).factorial : ℝ) *
        ∏ b ∈ π.parts, ∫ ω : TemperedField, ∏ i ∈ b, ω (f i) ∂μ.toMeasure

/-- A higher connected correlation of the magnetization field survives with pairwise disjoint closed supports. -/
def HasSeparatedConnectedMoment (μ : FieldLaw) : Prop :=
  ∃ (n : ℕ) (f : Fin n → RealTest), 3 ≤ n ∧
    Pairwise (fun i j => Disjoint (tsupport (f i : Point 2 → ℝ)) (tsupport (f j : Point 2 → ℝ))) ∧
    connectedMoment μ f ≠ 0

/-- Some real smeared field has a law different from every real Gaussian,
including a Gaussian of variance zero. -/
def HasNonGaussianMarginal (μ : FieldLaw) : Prop :=
  ∃ f : RealTest, ∀ (m : ℝ) (v : NNReal),
    μ.toMeasure.map (fun ω : TemperedField => ω f) ≠ ProbabilityTheory.gaussianReal m v

/-- Every quartet of nonzero nonnegative Schwartz tests has negative connected
four-point function. This includes disjoint supports as well as repeated tests. -/
def HasNegativeFourthCumulants (μ : FieldLaw) : Prop :=
  ∀ f : Fin 4 → RealTest, (∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x) →
    centeredFourthCumulant μ.toMeasure (fun i ω => ω (f i)) < 0

/-- A product test on which a centered Wightman field violates Wick factorization.
F and P encode the four-fold tensor and the ordered two-fold tensors of the same tests. -/
def HasNonzeroTruncatedFourPoint (W : NPointFamily 2) : Prop :=
  ∃ (f : Fin 4 → SchwartzMap (Point 2) ℂ) (F : Test 2 4) (P : Fin 4 → Fin 4 → Test 2 2),
    (∀ x, F x = ∏ i, f i (x i)) ∧
    (∀ i j x, P i j x = f i (x 0) * f j (x 1)) ∧
    W 4 F ≠ wickSum (fun i j => W 2 (P i j))

/-- A variance-normalized QFT limit with a non-Gaussian marginal, negative
Euclidean fourth cumulants and a nonzero truncated Wightman four-point distribution. -/
def IsNonGaussianQFTLimit (ν : CriticalState) (p : NormalizationTest) (a : ℕ → ℝ)
    (μ : FieldLaw) (R : WightmanFamily 2) : Prop :=
  IsQFTLimit ν p a μ R ∧ HasNonGaussianMarginal μ ∧
    HasNegativeFourthCumulants μ ∧ HasNonzeroTruncatedFourPoint R.W

/-! ## Scaling exponent -/

/-- Regular variation of the standard deviation as the lattice spacing tends to zero. -/
def HasScalingExponent (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (Δ : ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto (fun a => normalization ν p (r * a) / normalization ν p a)
    (𝓝[>] 0) (𝓝 (r ^ Δ))

/-- The ratio at any fixed scale other than one determines the index of regular variation. -/
theorem HasScalingExponent.unique
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationTest} {Δ Δ' : ℝ}
    (h : HasScalingExponent ν p Δ) (h' : HasScalingExponent ν p Δ') : Δ = Δ' := by
  exact (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).mp
    (tendsto_nhds_unique (h 2 (by norm_num)) (h' 2 (by norm_num)))

/-- A finite positive leading amplitude for the standard deviation. -/
def HasPowerLawNormalization (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationTest)
    (Δ amplitude : ℝ) : Prop :=
  0 < amplitude ∧
    Tendsto (fun a => normalization ν p a / a ^ Δ) (𝓝[>] 0) (𝓝 amplitude)

/-- A nonzero pure-power amplitude implies the corresponding scale-ratio law. -/
theorem HasPowerLawNormalization.hasScalingExponent
    {ν : ProbabilityMeasure SpinConfiguration} {p : NormalizationTest} {Δ amplitude : ℝ}
    (h : HasPowerLawNormalization ν p Δ amplitude) : HasScalingExponent ν p Δ := by
  intro r hr
  have hmul : Tendsto (fun a : ℝ => r * a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_const_nhds (x := r)).mul
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with a ha
      exact mul_pos hr ha
  have hratio := ((h.2.comp hmul).div h.2 h.1.ne').mul_const (r ^ Δ)
  apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (r ^ Δ)) by simpa [h.1.ne'] using hratio)
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)] with a ha
  rw [Real.mul_rpow hr.le (le_of_lt ha)]
  have h₁ := Real.rpow_pos_of_pos hr Δ
  have h₂ := Real.rpow_pos_of_pos ha Δ
  by_cases hz : normalization ν p a = 0
  · simp [hz]
  · field_simp

/-! ## Scale and conformal covariance -/

/-- Pull a Schwartz function back by the dilation x ↦ r x. -/
def dilateTest (r : ℝ) (hr : 0 < r) : RealTest →L[ℝ] RealTest :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr.ne') : Point 2 ≃L[ℝ] Point 2)

/-- A scalar field of dimension Δ is homogeneous in law. The factor r^(Δ-3)
includes the volume Jacobian because the tests are pulled back by x ↦ r x. -/
def IsScaleCovariant (μ : FieldLaw) (Δ : ℝ) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r) (n : ℕ) (f : Fin n → RealTest),
    μ.toMeasure.map (fun ω : TemperedField => fun i => ω (dilateTest r hr (f i))) =
      μ.toMeasure.map (fun ω : TemperedField => fun i => r ^ (Δ - 3) * ω (f i))

/-- The Euclidean radial coordinate of a spacetime point. -/
noncomputable def radius (x : Point 2) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- Each insertion of the magnetization field transforms with dimension Δ under similarities and unit inversion,
which generate the conformal group of the compactified space. Inversion is evaluated away from its pole. -/
def IsConformallyCovariant (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), Function.Injective x →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (v : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      K n (fun i => r • Q.mulVec (x i) + v) = r ^ (-(n : ℝ) * Δ) * K n x) ∧
    ((∀ i, x i ≠ 0) → K n (fun i => ((radius (x i)) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * Δ)) * K n x)

/-- Along a ray with nonzero direction, the two-point kernel scales with weight 2Δ. -/
theorem IsConformallyCovariant.two_point_on_ray {Δ : ℝ} {K : CorrelationKernel}
    (hcov : IsConformallyCovariant Δ K) (x u : Point 2) (hu : u ≠ 0) (r : ℝ) (hr : 0 < r) :
    K 2 ![r • u + x, x] = r ^ (-2 * Δ) * K 2 ![u, 0] := by
  have hinj : Function.Injective ![u, (0 : Point 2)] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpair : (fun i => r • (![u, (0 : Point 2)] i) + x) = ![r • u + x, x] := by
    funext i
    fin_cases i <;> simp
  have h := (hcov 2 ![u, 0] hinj).1 1 x r (by simp) hr
  simpa only [Matrix.one_mulVec, Nat.cast_ofNat, hpair] using h

/-- The full field law scales with the same dimension that governs its conformally
covariant separated correlations. -/
def IsConformalField (μ : FieldLaw) (Δ : ℝ) : Prop :=
  IsScaleCovariant μ Δ ∧
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧ IsConformallyCovariant Δ K

end QFTModel.Ising3D.QuantumFieldTheory
end
