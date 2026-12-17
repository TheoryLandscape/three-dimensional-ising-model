module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! A field law determines the smooth representatives of its moments on the
open set of distinct points. Products of real bump functions suffice to test
this locally, without any choice of values on the coincidence diagonals. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory

open MeasureTheory Filter Metric QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {μ η : FieldLaw} {K L : CorrelationKernel} {n : ℕ}

private theorem separated_nhds {x : Config 2 n} (hx : Function.Injective x) :
    ∀ᶠ y in 𝓝 x, Function.Injective y := by
  change ∀ᶠ y in 𝓝 x, ∀ i j : Fin n, y i = y j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hc : ContinuousAt (fun y : Config 2 n => y i - y j) x :=
    ((continuous_apply i).sub (continuous_apply j)).continuousAt
  filter_upwards [hc.eventually_ne (sub_ne_zero.mpr (hx.ne h))] with y hy
  exact fun e => (hy (sub_eq_zero.mpr e)).elim

/-- Read a real mixed moment by integrating its product test off the diagonals. -/
private theorem integral_product_test (hK : RepresentsSeparatedMoments μ K)
    (f : Fin n → RealTest) (φ : Config 2 n → ℝ) (hφ : ∀ y, φ y = ∏ i, f i (y i))
    (hc : HasCompactSupport φ) (hd : Disjoint (tsupport φ) (coincidenceLocus 2 n)) :
    Integrable (fun y => K n y * φ y) volume ∧
      (∫ y, K n y * φ y) = mixedMoment μ f := by
  obtain ⟨M, hM, hk⟩ := hK
  obtain ⟨_, t, ht, hm⟩ := hM n f
  have hs : tsupport (t : Config 2 n → ℂ) = tsupport φ := by
    unfold tsupport
    congr 1
    ext y
    simp only [Function.mem_support, ht, hφ, ne_eq, Complex.ofReal_eq_zero]
  have htc : HasCompactSupport (t : Config 2 n → ℂ) := by
    rw [HasCompactSupport, hs]
    exact hc
  obtain ⟨hi, he⟩ := (hk n).2 t htc (by rwa [hs])
  have hid : (fun y => (K n y : ℂ) * t y) = fun y => ((K n y * φ y : ℝ) : ℂ) := by
    funext y
    rw [ht, hφ, Complex.ofReal_mul]
  rw [hid] at hi he
  refine ⟨?_, Complex.ofReal_injective ?_⟩
  · simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hi.re
  · rw [← integral_complex_ofReal, ← he, hm]

/-- Changing field units by c multiplies every mixed moment of order n by cⁿ. -/
theorem mixedMoment_rescale (μ : FieldLaw) (c : ℝ) (f : Fin n → RealTest) :
    mixedMoment (μ.map (fun ω => c • ω)) f = c ^ n * mixedMoment μ f := by
  have h : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  unfold mixedMoment
  rw [ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_const_smul c).measurable.aemeasurable h.measurable.aestronglyMeasurable]
  simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, integral_const_mul]

/-- A change of field units supplies smooth kernels for the rescaled law
without any additional regularity hypothesis on that law. -/
theorem RepresentsSeparatedMoments.rescale (h : RepresentsSeparatedMoments μ K) (c : ℝ) :
    RepresentsSeparatedMoments (μ.map (fun ω => c • ω)) (fun n x => c ^ n * K n x) := by
  obtain ⟨M, hm, hk⟩ := h
  refine ⟨fun n => (c : ℂ) ^ n • M n, ?_, fun n => ⟨contDiffOn_const.mul (hk n).1, ?_⟩⟩
  · intro n f
    obtain ⟨hi, t, ht, he⟩ := hm n f
    refine ⟨?_, t, ht, ?_⟩
    · have hp : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
        continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
      rw [ProbabilityMeasure.toMeasure_map]
      apply (integrable_map_measure hp.measurable.aestronglyMeasurable
        (continuous_const_smul c).measurable.aemeasurable).mpr
      simpa only [Function.comp_def, smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
        Fin.prod_const] using hi.const_mul (c ^ n)
    · change (c : ℂ) ^ n * M n t = _
      rw [he, mixedMoment_rescale, Complex.ofReal_mul, Complex.ofReal_pow]
  · intro f hf hd
    obtain ⟨hi, he⟩ := (hk n).2 f hf hd
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc, smul_apply, smul_eq_mul,
      integral_const_mul, he, and_true]
    exact hi.const_mul _

/-- The values on the coincidence diagonals play no role in kernel uniqueness. -/
theorem RepresentsSeparatedMoments.eq_on_distinct
    (hK : RepresentsSeparatedMoments μ K) (hL : RepresentsSeparatedMoments μ L)
    {x : Config 2 n} (hx : Function.Injective x) : L n x = K n x := by
  let D := fun y => L n y - K n y
  have hs : {y : Config 2 n | Function.Injective y} ∈ 𝓝 x := separated_nhds hx
  have hcont : ContinuousAt D x := by
    obtain ⟨_, _, hk⟩ := hK
    obtain ⟨_, _, hl⟩ := hL
    exact ((hl n).1.continuousOn.continuousAt hs).sub ((hk n).1.continuousOn.continuousAt hs)
  by_contra hne
  have hpos : 0 < D x * D x := mul_self_pos.mpr (sub_ne_zero.mpr hne)
  have hnear : ∀ᶠ y in 𝓝 x, 0 < D x * D y :=
    continuousAt_const.eventually_lt (continuousAt_const.mul hcont) hpos
  -- A product of equal-radius bumps fits inside the region of strict sign.
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp ((separated_nhds hx).and hnear)
  let b (i : Fin n) : ContDiffBump (x i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : Fin n → RealTest := fun i => (b i).hasCompactSupport.toSchwartzMap (b i).contDiff
  let φ : Config 2 n → ℝ := fun y => ∏ i, f i (y i)
  have hφ : Function.support φ = ball x r := by
    ext y
    rw [Function.mem_support, mem_ball, dist_pi_lt_iff hr]
    simp only [φ, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
    exact forall_congr' fun i => Set.ext_iff.mp (b i).support_eq (y i)
  have ht : tsupport φ ⊆ closedBall x r := by
    rw [tsupport, hφ]
    exact closure_minimal ball_subset_closedBall isClosed_closedBall
  have hc : HasCompactSupport φ := (isCompact_closedBall x r).of_isClosed_subset
    (isClosed_tsupport φ) ht
  have hd : Disjoint (tsupport φ) (coincidenceLocus 2 n) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨i, j, hij, h⟩
    exact hij ((hb (ht hy)).1 h)
  obtain ⟨ik, mk⟩ := integral_product_test hK f φ (fun _ => rfl) hc hd
  obtain ⟨il, ml⟩ := integral_product_test hL f φ (fun _ => rfl) hc hd
  -- The signed discrepancy has positive integral here, but its two moments agree.
  let g := fun y => D x * (L n y * φ y - K n y * φ y)
  have ig : Integrable g volume := (il.sub ik).const_mul (D x)
  have hg (y) : g y = D x * D y * φ y := by
    simp only [g, D, mul_assoc, sub_mul]
  have hball (y) (hy : y ∈ ball x r) : 0 < g y := by
    rw [hg]
    refine mul_pos (hb (ball_subset_closedBall hy)).2 ?_
    exact lt_of_le_of_ne (Finset.prod_nonneg fun i _ => (b i).nonneg)
      (Ne.symm (Function.mem_support.mp (hφ.symm ▸ hy)))
  have hg0 : 0 ≤ g := by
    intro y
    by_cases hy : y ∈ ball x r
    · exact (hball y hy).le
    rw [← hφ, Function.mem_support, not_not] at hy
    simp [hg, hy]
  have hI : 0 < ∫ y, g y := (integral_pos_iff_support_of_nonneg hg0 ig).mpr
    (volume.measure_pos_of_mem_nhds (Filter.mem_of_superset (ball_mem_nhds x hr)
      fun y hy => (hball y hy).ne'))
  simp only [g, integral_const_mul, integral_sub il ik, ml, mk, sub_self,
    mul_zero, lt_self_iff_false] at hI

/-- At distinct insertions any two representing kernels transform by the same
power as the moments, even if the kernels were constructed independently. -/
theorem RepresentsSeparatedMoments.eq_of_rescale
    (hK : RepresentsSeparatedMoments μ K) (hL : RepresentsSeparatedMoments η L)
    (c : ℝ) (he : η = μ.map (fun ω => c • ω)) {x : Config 2 n} (hx : Function.Injective x) :
    L n x = c ^ n * K n x := by
  subst η
  exact (hK.rescale c).eq_on_distinct hL hx

end QFTModel.Ising3D.QuantumFieldTheory
end
