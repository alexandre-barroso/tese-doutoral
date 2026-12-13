import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

open MeasureTheory ProbabilityTheory Set Filter

namespace MSRContracao

noncomputable def variation {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  1 - (μ ⊓ ν).real univ

theorem variation_is_supremum {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsLUB {d : ℝ | ∃ S : Set X, MeasurableSet S ∧ d = |μ.real S - ν.real S|}
      (variation μ ν) := by
  let ξ := μ ⊓ ν
  letI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ inf_le_left
  have hξμ : ξ ≤ μ := inf_le_left
  have hξν : ξ ≤ ν := inf_le_right
  have hrealμ (S : Set X) : ξ.real S ≤ μ.real S :=
    ENNReal.toReal_mono (measure_ne_top μ S) (hξμ S)
  have hrealν (S : Set X) : ξ.real S ≤ ν.real S :=
    ENNReal.toReal_mono (measure_ne_top ν S) (hξν S)
  have hsum (τ : Measure X) [IsProbabilityMeasure τ] (S : Set X) (hS : MeasurableSet S) :
      τ.real S + τ.real Sᶜ = 1 := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top τ S) (measure_ne_top τ Sᶜ),
      measure_add_measure_compl hS, measure_univ]
    norm_num
  have hsumξ (S : Set X) (hS : MeasurableSet S) :
      ξ.real S + ξ.real Sᶜ = ξ.real univ := by
    simp only [measureReal_def]
    rw [← ENNReal.toReal_add (measure_ne_top ξ S) (measure_ne_top ξ Sᶜ),
      measure_add_measure_compl hS]
  constructor
  · rintro d ⟨S, hS, rfl⟩
    apply abs_le.mpr
    have hμ := hsum μ S hS
    have hν := hsum ν S hS
    have hξ := hsumξ S hS
    have h1 := hrealμ S
    have h2 := hrealν S
    have h3 := hrealμ Sᶜ
    have h4 := hrealν Sᶜ
    change -(1 - ξ.real univ) ≤ μ.real S - ν.real S ∧
      μ.real S - ν.real S ≤ 1 - ξ.real univ
    constructor <;> linarith
  · intro B hB
    have hlow : ENNReal.ofReal (1 - B) ≤ ξ univ := by
      change ENNReal.ofReal (1 - B) ≤ (μ ⊓ ν) univ
      rw [Measure.inf_apply MeasurableSet.univ]
      apply le_sInf
      rintro m ⟨t, rfl⟩
      simp only [inter_univ]
      let S := toMeasurable μ t
      have hS : MeasurableSet S := measurableSet_toMeasurable μ t
      have htS : t ⊆ S := subset_toMeasurable μ t
      have hbound : |μ.real S - ν.real S| ≤ B := hB ⟨S, hS, rfl⟩
      have hside : ν.real S - μ.real S ≤ B := by
        have hh := (abs_le.mp hbound).1
        linarith
      have hsume := hsum ν S hS
      have hμS : μ.real S = μ.real t := by simp [S, measureReal_def]
      have hνS : ν.real Sᶜ ≤ ν.real tᶜ :=
        ENNReal.toReal_mono (measure_ne_top ν tᶜ) (measure_mono (compl_subset_compl.mpr htS))
      apply (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ t, measure_ne_top ν tᶜ⟩)).mpr
      rw [ENNReal.toReal_add (measure_ne_top μ t) (measure_ne_top ν tᶜ)]
      change 1 - B ≤ μ.real t + ν.real tᶜ
      linarith
    have hh : 1 - B ≤ ξ.real univ :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ξ univ)).mp hlow
    change 1 - ξ.real univ ≤ B
    linarith


theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x

theorem probability_integral_oscillation {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hosc : ∀ x y, |f x - f y| ≤ ρ) :
    |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ ρ * variation μ ν := by
  let ξ := μ ⊓ ν
  letI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ inf_le_left
  have hξμ : ξ ≤ μ := inf_le_left
  have hξν : ξ ≤ ν := inf_le_right
  have hμdec : μ - ξ + ξ = μ := Measure.sub_add_cancel_of_le hξμ
  have hνdec : ν - ξ + ξ = ν := Measure.sub_add_cancel_of_le hξν
  have hrange : (range f).Nonempty := (Measure.nonempty_of_neZero μ).elim fun x => ⟨f x,x,rfl⟩
  have hbelow : BddBelow (range f) := ⟨0,by rintro y ⟨x,rfl⟩; exact hf0 x⟩
  let m := sInf (range f)
  have hmf : ∀ x, m ≤ f x := fun x => csInf_le hbelow ⟨x,rfl⟩
  have hfm : ∀ x, f x ≤ m + ρ := by
    intro x
    have hh : f x - ρ ≤ m := by
      apply le_csInf hrange
      rintro y ⟨z,rfl⟩
      have hh := (abs_le.mp (hosc x z)).2
      linarith
    linarith
  have hiμ := bounded_integrable μ f hf hf0 hf1
  have hiν := bounded_integrable ν f hf hf0 hf1
  have hiξ := hiμ.mono_measure hξμ
  have hiμr := hiμ.mono_measure (Measure.sub_le : μ - ξ ≤ μ)
  have hiνr := hiν.mono_measure (Measure.sub_le : ν - ξ ≤ ν)
  have hmμ : (μ - ξ).real univ = 1 - ξ.real univ := by
    have he := congrArg (fun τ : Measure X => (τ univ).toReal) hμdec
    simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top (μ - ξ) univ)
      (measure_ne_top ξ univ), measure_univ, ENNReal.toReal_one] at he
    change (μ - ξ).real univ + ξ.real univ = 1 at he
    linarith
  have hmν : (ν - ξ).real univ = 1 - ξ.real univ := by
    have he := congrArg (fun τ : Measure X => (τ univ).toReal) hνdec
    simp only [Measure.add_apply, ENNReal.toReal_add (measure_ne_top (ν - ξ) univ)
      (measure_ne_top ξ univ), measure_univ, ENNReal.toReal_one] at he
    change (ν - ξ).real univ + ξ.real univ = 1 at he
    linarith
  have hμlo := integral_mono (integrable_const m) hiμr hmf
  have hμhi := integral_mono hiμr (integrable_const (m + ρ)) hfm
  have hνlo := integral_mono (integrable_const m) hiνr hmf
  have hνhi := integral_mono hiνr (integrable_const (m + ρ)) hfm
  simp only [integral_const, smul_eq_mul, hmμ, hmν] at hμlo hμhi hνlo hνhi
  have hiμdec : (∫ x, f x ∂μ) = (∫ x, f x ∂(μ - ξ)) + (∫ x, f x ∂ξ) := by
    rw [← integral_add_measure hiμr hiξ, hμdec]
  have hiνdec : (∫ x, f x ∂ν) = (∫ x, f x ∂(ν - ξ)) + (∫ x, f x ∂ξ) := by
    rw [← integral_add_measure hiνr hiξ, hνdec]
  change |(∫ x, f x ∂μ) - (∫ x, f x ∂ν)| ≤ ρ * (1 - ξ.real univ)
  rw [hiμdec,hiνdec]
  apply abs_le.mpr
  constructor <;> nlinarith

#print axioms variation_is_supremum
#print axioms bounded_integrable
#print axioms probability_integral_oscillation

end MSRContracao

namespace MSRContracao

noncomputable def densityLaw {X : Type*} [MeasurableSpace X] (ρ : Measure X) (p : X → ℝ) : Measure X :=
  ρ.withDensity (fun x => ENNReal.ofReal (p x))

theorem density_law_probability {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p : X → ℝ) (hp : Integrable p ρ) (hp0 : ∀ x, 0 ≤ p x)
    (hmean : ∫ x, p x ∂ρ = 1) : IsProbabilityMeasure (densityLaw ρ p) := by
  constructor
  unfold densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hp (ae_of_all _ hp0), hmean]
  norm_num

theorem density_law_event {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p : X → ℝ) (hp : Integrable p ρ) (hp0 : ∀ x, 0 ≤ p x)
    (S : Set X) (hS : MeasurableSet S) :
    (densityLaw ρ p).real S = ∫ x in S, p x ∂ρ := by
  unfold densityLaw
  change (ρ.withDensity (fun x => ENNReal.ofReal (p x)) S).toReal = _
  rw [withDensity_apply _ hS,
    ← ofReal_integral_eq_lintegral_ofReal (hp.mono_measure Measure.restrict_le_self) (ae_of_all _ hp0),
    ENNReal.toReal_ofReal (integral_nonneg hp0)]

theorem positive_integrals_half {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (f : X → ℝ) (hf : Integrable f ρ) (hmean : ∫ x, f x ∂ρ = 0) :
    (∫ x, max (f x) 0 ∂ρ) = (∫ x, |f x| ∂ρ) / 2 ∧
    (∫ x, max (-f x) 0 ∂ρ) = (∫ x, |f x| ∂ρ) / 2 := by
  have hp := integral_abs_eq_two_mul_integral_posPart_sub_integral hf
  have hn := integral_abs_eq_two_mul_integral_negPart_add_integral hf
  simp only [PosPart.posPart, NegPart.negPart, hmean, sub_zero, add_zero] at hp hn
  constructor <;> linarith

theorem event_integral_half_abs_bound {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (f : X → ℝ) (hf : Integrable f ρ) (hmean : ∫ x, f x ∂ρ = 0)
    (S : Set X) (hS : MeasurableSet S) :
    |∫ x in S, f x ∂ρ| ≤ (∫ x, |f x| ∂ρ) / 2 := by
  have hparts := positive_integrals_half ρ f hf hmean
  have hip := hf.sup (integrable_zero _ _ ρ)
  have hin := hf.neg.sup (integrable_zero _ _ ρ)
  have hif := hf.indicator hS
  have hup := integral_mono hif hip (fun x => by
    by_cases hx : x ∈ S
    · simpa [indicator_of_mem hx] using le_max_left (f x) 0
    · simp [indicator_of_notMem hx])
  have hlo := integral_mono hif.neg hin (fun x => by
    by_cases hx : x ∈ S
    · simpa [indicator_of_mem hx] using le_max_left (-f x) 0
    · simp [indicator_of_notMem hx])
  rw [integral_indicator hS] at hup
  change (∫ x in S, f x ∂ρ) ≤ ∫ x, max (f x) 0 ∂ρ at hup
  change (∫ x, -(S.indicator f x) ∂ρ) ≤ ∫ x, max (-f x) 0 ∂ρ at hlo
  rw [integral_neg,integral_indicator hS] at hlo
  rw [hparts.1] at hup
  rw [hparts.2] at hlo
  exact abs_le.mpr ⟨by linarith,hup⟩

#print axioms density_law_probability
#print axioms density_law_event
#print axioms positive_integrals_half
#print axioms event_integral_half_abs_bound

end MSRContracao



namespace MSRContracao

theorem kernel_event_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (μ : Measure X) (S : Set Y) (hS : MeasurableSet S) :
    (K ∘ₘ μ).real S = ∫ x, (K x).real S ∂μ := by
  change ((K ∘ₘ μ) S).toReal = ∫ x, (K x S).toReal ∂μ
  rw [Measure.bind_apply hS K.aemeasurable]
  symm
  exact integral_toReal (K.measurable_coe hS).aemeasurable
    (ae_of_all _ fun x => measure_lt_top (K x) S)

theorem dobrushin_contraction {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hrows : ∀ x y, variation (K x) (K y) ≤ ρ) :
    variation (K ∘ₘ μ) (K ∘ₘ ν) ≤ ρ * variation μ ν := by
  apply (variation_is_supremum (K ∘ₘ μ) (K ∘ₘ ν)).2
  rintro d ⟨S,hS,rfl⟩
  rw [kernel_event_integral K μ S hS,kernel_event_integral K ν S hS]
  apply probability_integral_oscillation μ ν _ (K.measurable_coe hS).ennreal_toReal
    (fun x => ENNReal.toReal_nonneg) ?_ ρ hρ ?_
  · intro x
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (by simpa using prob_le_one (μ := K x) (s := S))
  · intro x y
    exact ((variation_is_supremum (K x) (K y)).1 ⟨S,hS,rfl⟩).trans (hrows x y)

#print axioms kernel_event_integral
#print axioms dobrushin_contraction

end MSRContracao

namespace MSRContracao

noncomputable def evolve {X : Type*} [MeasurableSpace X]
    (K : ℕ → Kernel X X) (μ : Measure X) : ℕ → Measure X
  | 0 => μ
  | n + 1 => K n ∘ₘ evolve K μ n

theorem evolve_probability {X : Type*} [MeasurableSpace X]
    (K : ℕ → Kernel X X) (hK : ∀ n, IsMarkovKernel (K n))
    (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) : IsProbabilityMeasure (evolve K μ n) := by
  induction n with
  | zero => simpa [evolve] using (inferInstance : IsProbabilityMeasure μ)
  | succ n ih =>
    letI := ih
    letI := hK n
    dsimp only [evolve]
    infer_instance

theorem iterated_dobrushin {X : Type*} [MeasurableSpace X]
    (K : ℕ → Kernel X X) (hK : ∀ n, IsMarkovKernel (K n))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (ρ d : ℝ) (hρ : 0 ≤ ρ)
    (hrows : ∀ n x y, variation (K n x) (K n y) ≤ ρ)
    (hinit : variation μ ν ≤ d) (n : ℕ) :
    variation (evolve K μ n) (evolve K ν n) ≤ d * ρ ^ n := by
  induction n with
  | zero => simpa [evolve] using hinit
  | succ n ih =>
    letI := evolve_probability K hK μ n
    letI := evolve_probability K hK ν n
    letI := hK n
    have hc := dobrushin_contraction (K n) (evolve K μ n) (evolve K ν n) ρ hρ (hrows n)
    have hm := mul_le_mul_of_nonneg_left ih hρ
    calc
      _ ≤ ρ * variation (evolve K μ n) (evolve K ν n) := hc
      _ ≤ ρ * (d * ρ ^ n) := hm
      _ = d * ρ ^ (n + 1) := by rw [pow_succ]; ring

noncomputable def transitionRate (β : ℝ) := Real.tanh (5 * β / 4)
noncomputable def initialRate (β Δ : ℝ) := Real.tanh (5 * β * Δ)

theorem kernel_chain_tanh_bound {X : Type*} [MeasurableSpace X]
    (K : ℕ → Kernel X X) (hK : ∀ n, IsMarkovKernel (K n))
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (β Δ : ℝ) (hβ : 0 ≤ β)
    (hrows : ∀ n x y, variation (K n x) (K n y) ≤ Real.tanh ((5 * β) / 4))
    (hinit : variation μ ν ≤ Real.tanh ((20 * β * Δ) / 4)) (n : ℕ) :
    variation (evolve K μ n) (evolve K ν n) ≤ initialRate β Δ * transitionRate β ^ n := by
  have hρ : 0 ≤ Real.tanh (5 * β / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  have he : (20 * β * Δ) / 4 = 5 * β * Δ := by ring
  rw [he] at hinit
  exact iterated_dobrushin K hK μ ν _ _ hρ hrows hinit n

#print axioms evolve_probability
#print axioms iterated_dobrushin
#print axioms kernel_chain_tanh_bound

end MSRContracao

namespace MSRContracao

theorem entropy_lower_half (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    2*t*Real.log 2 ≤ Real.binEntropy t := by
  have hc := Real.strictConcave_binEntropy.concaveOn
  have hh := hc.2 (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1/2:ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1-2*t by linarith) (show 0 ≤ 2*t by linarith)
    (show (1-2*t)+(2*t)=1 by ring)
  simp only [smul_eq_mul] at hh
  have hhalf : Real.binEntropy (1/2) = Real.log 2 := by
    simpa using Real.binEntropy_two_inv
  have hpoint : (1-2*t)*(0:ℝ)+(2*t)*(1/2)=t := by ring
  rw [hpoint,Real.binEntropy_zero,hhalf] at hh
  simpa using hh

theorem entropy_chord (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-|2*t-1|)*Real.log 2 ≤ Real.binEntropy t := by
  by_cases hh : t ≤ 1/2
  · have h := entropy_lower_half t ht hh
    rw [abs_of_nonpos (by linarith : 2*t-1 ≤ 0)]
    nlinarith
  · have h := entropy_lower_half (1-t) (by linarith) (by linarith)
    rw [Real.binEntropy_one_sub] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*t-1)]
    nlinarith

theorem binary_information_pointwise (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    1-Real.binEntropy t / Real.log 2 ≤ |2*t-1| := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := entropy_chord t ht ht'
  have hh : (1-|2*t-1|) ≤ Real.binEntropy t / Real.log 2 :=
    (le_div_iff₀ hl).mpr h
  linarith


#print axioms entropy_lower_half
#print axioms entropy_chord
#print axioms binary_information_pointwise

end MSRContracao

namespace MSRContracao

noncomputable def balancedPosterior (p q : ℝ) := q / (p + q)
noncomputable def balancedMixture (p q : ℝ) := (p + q) / 2
noncomputable def balancedInformation (p q : ℝ) :=
  balancedMixture p q * (1 - Real.binEntropy (balancedPosterior p q) / Real.log 2)

theorem balanced_posterior_bounds (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ balancedPosterior p q ∧ balancedPosterior p q ≤ 1 := by
  by_cases hz : p + q = 0
  · have hq0 : q = 0 := by linarith
    simp [balancedPosterior,hz,hq0]
  · have hd : 0 < p + q := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    exact ⟨div_nonneg hq hd.le, (div_le_one hd).mpr (by linarith)⟩

theorem balanced_variation_identity (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    balancedMixture p q * |2 * balancedPosterior p q - 1| = |p - q| / 2 := by
  by_cases hz : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [balancedMixture,balancedPosterior,hp0,hq0]
  · have hd : 0 < p + q := lt_of_le_of_ne (by linarith) (Ne.symm hz)
    have he : 2 * balancedPosterior p q - 1 = (q - p) / (p + q) := by
      unfold balancedPosterior
      field_simp
      <;> ring
    rw [he,abs_div,abs_of_pos hd]
    unfold balancedMixture
    rw [abs_sub_comm q p]
    field_simp

theorem balanced_information_bounds (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ balancedInformation p q ∧ balancedInformation p q ≤ |p - q| / 2 := by
  have hpost := balanced_posterior_bounds p q hp hq
  have hm : 0 ≤ balancedMixture p q := by unfold balancedMixture; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : Real.binEntropy (balancedPosterior p q) / Real.log 2 ≤ 1 :=
    (div_le_one hl).mpr Real.binEntropy_le_log_two
  constructor
  · exact mul_nonneg hm (by linarith)
  · have hi := binary_information_pointwise _ hpost.1 hpost.2
    have hw := mul_le_mul_of_nonneg_left hi hm
    rw [balanced_variation_identity p q hp hq] at hw
    exact hw

theorem balanced_information_integrable {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) :
    Integrable (fun x => balancedInformation (p x) (q x)) ρ := by
  have hm : AEStronglyMeasurable (fun x => balancedInformation (p x) (q x)) ρ := by
    unfold balancedInformation balancedMixture balancedPosterior
    have hmeas : AEMeasurable (fun x => (p x + q x) / 2 *
        (1 - Real.binEntropy (q x / (p x + q x)) / Real.log 2)) ρ :=
      ((hp.aemeasurable.add hq.aemeasurable).div aemeasurable_const).mul
        (aemeasurable_const.sub
          ((Real.binEntropy_continuous.measurable.comp_aemeasurable
            (hq.aemeasurable.div (hp.aemeasurable.add hq.aemeasurable))).div aemeasurable_const))
    exact hmeas.aestronglyMeasurable
  refine ((hp.sub hq).abs.div_const 2).mono' hm ?_
  exact ae_of_all _ fun x => by
    have h := balanced_information_bounds (p x) (q x) (hp0 x) (hq0 x)
    simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2

theorem balanced_information_le_density_variation {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) :
    (∫ x, balancedInformation (p x) (q x) ∂ρ) ≤ ∫ x, |p x - q x| / 2 ∂ρ := by
  exact integral_mono (balanced_information_integrable ρ p q hp hq hp0 hq0)
    ((hp.sub hq).abs.div_const 2) (fun x => (balanced_information_bounds _ _ (hp0 x) (hq0 x)).2)

#print axioms balanced_posterior_bounds
#print axioms balanced_variation_identity
#print axioms balanced_information_bounds
#print axioms balanced_information_integrable
#print axioms balanced_information_le_density_variation

end MSRContracao

namespace MSRContracao

theorem positive_event_integral {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (f : X → ℝ) (hf : Integrable f ρ) (hfm : Measurable f) :
    (∫ x in {x | 0 ≤ f x}, f x ∂ρ) = ∫ x, max (f x) 0 ∂ρ := by
  rw [← integral_indicator (measurableSet_le measurable_const hfm)]
  congr 1
  funext x
  by_cases hx : 0 ≤ f x
  · simp [hx,max_eq_left hx]
  · simp [hx,max_eq_right (le_of_not_ge hx)]

theorem density_variation_formula {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    variation (densityLaw ρ p) (densityLaw ρ q) = (∫ x, |p x - q x| ∂ρ) / 2 := by
  letI := density_law_probability ρ p hp hp0 hpmean
  letI := density_law_probability ρ q hq hq0 hqmean
  have hdiff : ∫ x, p x - q x ∂ρ = 0 := by rw [integral_sub hp hq,hpmean,hqmean]; norm_num
  have hset (S : Set X) (hS : MeasurableSet S) :
      (densityLaw ρ p).real S - (densityLaw ρ q).real S = ∫ x in S, p x - q x ∂ρ := by
    rw [density_law_event ρ p hp hp0 S hS,density_law_event ρ q hq hq0 S hS,
      integral_sub (hp.mono_measure Measure.restrict_le_self) (hq.mono_measure Measure.restrict_le_self)]
  apply le_antisymm
  · apply (variation_is_supremum (densityLaw ρ p) (densityLaw ρ q)).2
    rintro d ⟨S,hS,rfl⟩
    rw [hset S hS]
    exact event_integral_half_abs_bound ρ _ (hp.sub hq) hdiff S hS
  · let S := {x | 0 ≤ p x - q x}
    have hS : MeasurableSet S := measurableSet_le measurable_const (hpm.sub hqm)
    have hval := positive_event_integral ρ _ (hp.sub hq) (hpm.sub hqm)
    have hparts := (positive_integrals_half ρ _ (hp.sub hq) hdiff).1
    have hv := (variation_is_supremum (densityLaw ρ p) (densityLaw ρ q)).1 ⟨S,hS,rfl⟩
    rw [hset S hS] at hv
    dsimp only [S] at hv
    simp only [Pi.sub_apply] at hval hparts
    rw [hval,hparts] at hv
    rw [abs_of_nonneg (div_nonneg (integral_nonneg fun x => abs_nonneg _) (by norm_num))] at hv
    exact hv

theorem balanced_information_le_actual_variation {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    (∫ x, balancedInformation (p x) (q x) ∂ρ) ≤ variation (densityLaw ρ p) (densityLaw ρ q) := by
  rw [density_variation_formula ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean,
    ← integral_div]
  exact balanced_information_le_density_variation ρ p q hp hq hp0 hq0

#print axioms positive_event_integral
#print axioms density_variation_formula
#print axioms balanced_information_le_actual_variation

end MSRContracao

namespace MSRContracao

noncomputable def randomizedSuccess (p q t : ℝ) := t * p + (1 - t) * q
noncomputable def bayesDecision (p q : ℝ) := if q ≤ p then (1 : ℝ) else 0

theorem randomized_success_le_max (p q t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    randomizedSuccess p q t ≤ max p q := by
  have hp := le_max_left p q
  have hq := le_max_right p q
  unfold randomizedSuccess
  nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hp),
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hq)]

theorem bayes_success_max (p q : ℝ) : randomizedSuccess p q (bayesDecision p q) = max p q := by
  by_cases hh : q ≤ p
  · simp [bayesDecision,randomizedSuccess,hh,max_eq_left hh]
  · simp [bayesDecision,randomizedSuccess,hh,max_eq_right (le_of_not_ge hh)]

theorem max_density_identity (p q : ℝ) : max p q = (p + q + |p - q|) / 2 := by
  by_cases hh : q ≤ p
  · rw [max_eq_left hh,abs_of_nonneg (sub_nonneg.mpr hh)]
    ring
  · rw [max_eq_right (le_of_not_ge hh),abs_of_nonpos (by linarith)]
    ring

theorem bayes_accuracy_formula {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    (∫ x, randomizedSuccess (p x) (q x) (bayesDecision (p x) (q x)) ∂ρ) / 2 =
      (1 + variation (densityLaw ρ p) (densityLaw ρ q)) / 2 := by
  simp_rw [bayes_success_max,max_density_identity]
  have hi : (∫ x, p x + q x + |p x - q x| ∂ρ) = 2 + ∫ x, |p x - q x| ∂ρ := by
    calc
      _ = (∫ x, p x + q x ∂ρ) + (∫ x, |p x - q x| ∂ρ) :=
        integral_add (hp.add hq) (hp.sub hq).abs
      _ = _ := by rw [integral_add hp hq,hpmean,hqmean]; norm_num
  rw [integral_div,hi,density_variation_formula ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean]
  ring

theorem randomized_success_integrable {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q t : X → ℝ) (hp : Integrable p ρ) (hq : Integrable q ρ)
    (ht : Measurable t) (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1) :
    Integrable (fun x => randomizedSuccess (p x) (q x) (t x)) ρ := by
  have htp : Integrable (fun x => t x * p x) ρ := by
    refine hp.mono' (ht.aestronglyMeasurable.mul hp.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (ht0 x) (hp0 x))]
      nlinarith [mul_nonneg (sub_nonneg.mpr (ht1 x)) (hp0 x)]
  have htq : Integrable (fun x => (1 - t x) * q x) ρ := by
    refine hq.mono' ((aestronglyMeasurable_const.sub ht.aestronglyMeasurable).mul hq.aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (ht1 x)) (hq0 x))]
      nlinarith [mul_nonneg (ht0 x) (hq0 x)]
  exact htp.add htq

theorem all_randomized_decisions_bound {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q t : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ) (ht : Measurable t)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (ht0 : ∀ x, 0 ≤ t x) (ht1 : ∀ x, t x ≤ 1)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    (∫ x, randomizedSuccess (p x) (q x) (t x) ∂ρ) / 2 ≤
      (1 + variation (densityLaw ρ p) (densityLaw ρ q)) / 2 := by
  rw [← bayes_accuracy_formula ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hb : Integrable (fun x => randomizedSuccess (p x) (q x)
      (bayesDecision (p x) (q x))) ρ := by
    apply (hp.sup hq).congr
    exact ae_of_all _ fun x => (bayes_success_max (p x) (q x)).symm
  apply integral_mono (randomized_success_integrable ρ p q t hp hq ht hp0 hq0 ht0 ht1) hb
  intro x
  change randomizedSuccess (p x) (q x) (t x) ≤ randomizedSuccess (p x) (q x) (bayesDecision (p x) (q x))
  rw [bayes_success_max]
  exact randomized_success_le_max _ _ _ (ht0 x) (ht1 x)

theorem bayes_measurable {X : Type*} [MeasurableSpace X] (p q : X → ℝ)
    (hp : Measurable p) (hq : Measurable q) :
    Measurable (fun x => bayesDecision (p x) (q x)) := by
  exact Measurable.ite (measurableSet_le hq hp) measurable_const measurable_const

theorem common_kernel_nonexpansive {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    variation (K ∘ₘ μ) (K ∘ₘ ν) ≤ variation μ ν := by
  have h := dobrushin_contraction K μ ν 1 (by norm_num) (fun x y => by
    unfold variation
    have hn : 0 ≤ (K x ⊓ K y).real univ := ENNReal.toReal_nonneg
    linarith)
  simpa only [one_mul] using h

#print axioms randomized_success_le_max
#print axioms bayes_success_max
#print axioms max_density_identity
#print axioms bayes_accuracy_formula
#print axioms randomized_success_integrable
#print axioms all_randomized_decisions_bound
#print axioms bayes_measurable
#print axioms common_kernel_nonexpansive

end MSRContracao

namespace MSRContracao

noncomputable def densityKernel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] (q : X → Y → ℝ) : Kernel X Y :=
  (Kernel.const X ρ).withDensity (fun x y => ENNReal.ofReal (q x y))

theorem density_kernel_apply {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] (q : X → Y → ℝ)
    (hq : Measurable (Function.uncurry q)) (x : X) :
    densityKernel ρ q x = densityLaw ρ (q x) := by
  unfold densityKernel densityLaw
  rw [Kernel.withDensity_apply _ hq.ennreal_ofReal]
  rfl

theorem density_kernel_markov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] (q : X → Y → ℝ)
    (hqm : Measurable (Function.uncurry q)) (hq0 : ∀ x y, 0 ≤ q x y)
    (hqi : ∀ x, Integrable (q x) ρ) (hqn : ∀ x, ∫ y, q x y ∂ρ = 1) :
    IsMarkovKernel (densityKernel ρ q) := by
  constructor
  intro x
  rw [density_kernel_apply ρ q hqm x]
  exact density_law_probability ρ (q x) (hqi x) (hq0 x) (hqn x)

#print axioms density_kernel_apply
#print axioms density_kernel_markov

end MSRContracao

namespace MSRContracao

noncomputable def balancedLaw {X : Type*} [MeasurableSpace X] (ρ : Measure X) (p q : X → ℝ) :=
  densityLaw ρ (fun x => balancedMixture (p x) (q x))

noncomputable def balancedMutualInformation {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) :=
  1 - ∫ x, Real.binEntropy (balancedPosterior (p x) (q x)) / Real.log 2 ∂balancedLaw ρ p q

theorem density_law_integral {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p g : X → ℝ) (hpm : Measurable p) (hp0 : ∀ x, 0 ≤ p x) :
    (∫ x, g x ∂densityLaw ρ p) = ∫ x, p x * g x ∂ρ := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
    (ae_of_all _ fun x => ENNReal.ofReal_lt_top) g]
  simp only [ENNReal.toReal_ofReal (hp0 _),smul_eq_mul]

theorem balanced_law_identity {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x) :
    balancedLaw ρ p q = ENNReal.ofReal (1 / 2 : ℝ) • (densityLaw ρ p + densityLaw ρ q) := by
  have hf : (fun x => ENNReal.ofReal (balancedMixture (p x) (q x))) =
      ENNReal.ofReal (1 / 2 : ℝ) • (fun x => ENNReal.ofReal (p x) + ENNReal.ofReal (q x)) := by
    funext x
    change ENNReal.ofReal ((p x + q x) / 2) =
      ENNReal.ofReal (1 / 2 : ℝ) * (ENNReal.ofReal (p x) + ENNReal.ofReal (q x))
    rw [← ENNReal.ofReal_add (hp0 x) (hq0 x),← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]
    congr 1
    ring
  unfold balancedLaw densityLaw
  rw [hf]
  change ρ.withDensity (ENNReal.ofReal (1 / 2 : ℝ) •
    ((fun x => ENNReal.ofReal (p x)) + (fun x => ENNReal.ofReal (q x)))) = _
  rw [withDensity_smul _ (hpm.ennreal_ofReal.add hqm.ennreal_ofReal),
    withDensity_add_left hpm.ennreal_ofReal]

theorem balanced_law_probability {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    IsProbabilityMeasure (balancedLaw ρ p q) := by
  apply density_law_probability ρ _ ((hp.add hq).div_const 2)
    (fun x => div_nonneg (add_nonneg (hp0 x) (hq0 x)) (by norm_num))
  have hsum : (∫ x, (p + q) x ∂ρ) = 2 := by
    calc
      _ = (∫ x, p x ∂ρ) + (∫ x, q x ∂ρ) := integral_add hp hq
      _ = 2 := by rw [hpmean,hqmean]; norm_num
  rw [integral_div,hsum]
  norm_num

theorem balanced_information_identification {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    balancedMutualInformation ρ p q = ∫ x, balancedInformation (p x) (q x) ∂ρ := by
  letI := balanced_law_probability ρ p q hp hq hp0 hq0 hpmean hqmean
  have hmixm : Measurable (fun x => balancedMixture (p x) (q x)) :=
    (hpm.add hqm).div measurable_const
  have hbitm : Measurable (fun x => Real.binEntropy (balancedPosterior (p x) (q x)) / Real.log 2) :=
    (Real.binEntropy_continuous.measurable.comp (hqm.div (hpm.add hqm))).div measurable_const
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbit0 : ∀ x, 0 ≤ Real.binEntropy (balancedPosterior (p x) (q x)) / Real.log 2 := by
    intro x
    have hh := balanced_posterior_bounds _ _ (hp0 x) (hq0 x)
    exact div_nonneg (Real.binEntropy_nonneg hh.1 hh.2) hl.le
  have hbit1 : ∀ x, Real.binEntropy (balancedPosterior (p x) (q x)) / Real.log 2 ≤ 1 :=
    fun x => (div_le_one hl).mpr Real.binEntropy_le_log_two
  have hi := bounded_integrable (balancedLaw ρ p q) _ hbitm hbit0 hbit1
  calc
    _ = (∫ x, 1 - Real.binEntropy (balancedPosterior (p x) (q x)) / Real.log 2 ∂balancedLaw ρ p q) := by
      rw [integral_sub (integrable_const _) hi]
      simp [balancedMutualInformation]
    _ = _ := density_law_integral ρ _ _ hmixm
      (fun x => div_nonneg (add_nonneg (hp0 x) (hq0 x)) (by norm_num))

theorem actual_balanced_mutual_information_le_TV {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    balancedMutualInformation ρ p q ≤ variation (densityLaw ρ p) (densityLaw ρ q) := by
  rw [balanced_information_identification ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean]
  exact balanced_information_le_actual_variation ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean

#print axioms density_law_integral
#print axioms balanced_law_identity
#print axioms balanced_law_probability
#print axioms balanced_information_identification
#print axioms actual_balanced_mutual_information_le_TV

end MSRContracao

namespace MSRContracao

noncomputable def chord (a b c w : ℝ) := ((b-w)*(c-a)+(w-a)*(b-c))/(b-a)

theorem absolute_chord (a b c w : ℝ) (hab : a < b)
    (hc : a ≤ c ∧ c ≤ b) (hw : a ≤ w ∧ w ≤ b) : |w-c| ≤ chord a b c w := by
  have hd : 0 < b-a := sub_pos.mpr hab
  have h₁ : w-c ≤ chord a b c w := by
    apply (le_div_iff₀ hd).mpr
    have hprod := mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hw.1)
    nlinarith
  have h₂ : -(w-c) ≤ chord a b c w := by
    apply (le_div_iff₀ hd).mpr
    have hprod := mul_nonneg (sub_nonneg.mpr hc.1) (sub_nonneg.mpr hw.2)
    nlinarith
  exact abs_le.mpr ⟨by linarith,h₁⟩

theorem chord_affine (a b c w : ℝ) (hab : a ≠ b) :
    chord a b c w = ((a+b-2*c)/(b-a))*w + (c*(a+b)-2*a*b)/(b-a) := by
  dsimp [chord]
  field_simp
  <;> ring

theorem mean_bounds {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (w : A → ℝ) (a b : ℝ)
    (hw : Integrable w μ) (hwb : ∀ᵐ x ∂μ, a ≤ w x ∧ w x ≤ b) :
    a ≤ (∫ x, w x ∂μ) ∧ (∫ x, w x ∂μ) ≤ b := by
  constructor
  · have h := integral_mono_ae (integrable_const a) hw (by
      filter_upwards [hwb] with x hx
      exact hx.1)
    simpa using h
  · have h := integral_mono_ae hw (integrable_const b) (by
      filter_upwards [hwb] with x hx
      exact hx.2)
    simpa using h

theorem mean_absolute_deviation {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : A → ℝ) (a b c : ℝ)
    (hab : a < b) (hw : Integrable w μ)
    (hwb : ∀ᵐ x ∂μ, a ≤ w x ∧ w x ≤ b) (hc : (∫ x, w x ∂μ) = c) :
    (∫ x, |w x-c| ∂μ) ≤ 2*(b-c)*(c-a)/(b-a) := by
  have hcb := mean_bounds μ w a b hw hwb
  rw [hc] at hcb
  let k := (a+b-2*c)/(b-a)
  let z := (c*(a+b)-2*a*b)/(b-a)
  have hch : Integrable (fun x => chord a b c (w x)) μ := by
    have hh := (hw.const_mul k).add (integrable_const z)
    exact hh.congr (Filter.Eventually.of_forall (fun x =>
      (chord_affine a b c (w x) (ne_of_lt hab)).symm))
  have hle := integral_mono_ae ((hw.sub (integrable_const c)).abs) hch (by
    filter_upwards [hwb] with x hx
    exact absolute_chord a b c (w x) hab hcb hx)
  have he : (∫ x, chord a b c (w x) ∂μ) = k*c+z := by
    have hfun : (fun x => chord a b c (w x)) = (fun x => k*w x+z) := by
      funext x
      exact chord_affine a b c (w x) (ne_of_lt hab)
    rw [hfun,integral_add (hw.const_mul k) (integrable_const z),integral_const_mul,hc]
    simp
  rw [he] at hle
  have haff : k*c+z = 2*(b-c)*(c-a)/(b-a) := by
    dsimp [k,z]
    field_simp
    <;> ring
  simpa only [haff,Pi.sub_apply] using hle

theorem sharp_scalar (a b c : ℝ) (ha : 0 < a) (hab : a < b) (hc : 0 < c) :
    (b-c)*(c-a)/(c*(b-a)) ≤
      (Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a) := by
  have hb : 0 < b := lt_trans ha hab
  have hsqa := Real.sq_sqrt ha.le
  have hsqb := Real.sq_sqrt hb.le
  have hpa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hpb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hid : (Real.sqrt b-Real.sqrt a)*(c*(b-a)) -
      ((b-c)*(c-a))*(Real.sqrt b+Real.sqrt a) =
      (Real.sqrt b+Real.sqrt a)*(c-Real.sqrt a*Real.sqrt b)^2 := by
    have hh : (Real.sqrt b-Real.sqrt a)*(c*((Real.sqrt b)^2-(Real.sqrt a)^2)) -
        (((Real.sqrt b)^2-c)*(c-(Real.sqrt a)^2))*(Real.sqrt b+Real.sqrt a) =
        (Real.sqrt b+Real.sqrt a)*(c-Real.sqrt a*Real.sqrt b)^2 := by ring
    simpa only [hsqa,hsqb] using hh
  apply (div_le_div_iff₀ (mul_pos hc (sub_pos.mpr hab)) (add_pos hpb hpa)).mpr
  have hh := mul_nonneg (add_nonneg hpb.le hpa.le)
    (sq_nonneg (c-Real.sqrt a*Real.sqrt b))
  nlinarith

theorem reweighted_variation_bound {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (w : A → ℝ) (a b c : ℝ)
    (ha : 0 < a) (hab : a < b) (hw : Integrable w μ)
    (hwb : ∀ᵐ x ∂μ, a ≤ w x ∧ w x ≤ b) (hc : (∫ x, w x ∂μ) = c) :
    (∫ x, |w x/c-1| ∂μ)/2 ≤
      (Real.sqrt b-Real.sqrt a)/(Real.sqrt b+Real.sqrt a) := by
  have hcb := mean_bounds μ w a b hw hwb
  rw [hc] at hcb
  have hcp : 0 < c := lt_of_lt_of_le ha hcb.1
  have hdev := mean_absolute_deviation μ w a b c hab hw hwb hc
  have hpoint : ∀ x, |w x/c-1| = |w x-c|/c := by
    intro x
    have he : w x/c-1=(w x-c)/c := by field_simp <;> ring
    rw [he,abs_div,abs_of_pos hcp]
  have he : (∫ x, |w x/c-1| ∂μ)/2 = (∫ x, |w x-c| ∂μ)/(2*c) := by
    simp_rw [hpoint,div_eq_mul_inv,integral_mul_const]
    ring
  rw [he]
  have hdiv := div_le_div_of_nonneg_right hdev (show 0 ≤ 2*c by positivity)
  calc
    _ ≤ (2*(b-c)*(c-a)/(b-a))/(2*c) := hdiv
    _ = (b-c)*(c-a)/(c*(b-a)) := by field_simp <;> ring
    _ ≤ _ := sharp_scalar a b c ha hab hcp


#print axioms absolute_chord
#print axioms chord_affine
#print axioms mean_bounds
#print axioms mean_absolute_deviation
#print axioms sharp_scalar
#print axioms reweighted_variation_bound

end MSRContracao

namespace MSRContracao

theorem reweighted_actual_variation {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (w : X → ℝ) (hw : Measurable w)
    (a b c : ℝ) (ha : 0 < a) (hab : a < b)
    (hwb : ∀ x, a ≤ w x ∧ w x ≤ b) (hmean : ∫ x, w x ∂P = c) :
    variation P (densityLaw P (fun x => w x / c)) ≤
      (Real.sqrt b - Real.sqrt a) / (Real.sqrt b + Real.sqrt a) := by
  have hiw : Integrable w P := by
    refine (integrable_const b).mono' hw.aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (ha.le.trans (hwb x).1)]
      exact (hwb x).2
  have hmc := (mean_bounds P w a b hiw (ae_of_all _ hwb)).1
  rw [hmean] at hmc
  have hc : 0 < c := ha.trans_le hmc
  have hiq : Integrable (fun x => w x / c) P := hiw.div_const c
  have hqm : Measurable (fun x => w x / c) := hw.div measurable_const
  have hq0 : ∀ x, 0 ≤ w x / c := fun x => div_nonneg (ha.le.trans (hwb x).1) hc.le
  have hqn : ∫ x, w x / c ∂P = 1 := by rw [integral_div,hmean,div_self (ne_of_gt hc)]
  have hone : densityLaw P (fun _ => (1 : ℝ)) = P := by
    unfold densityLaw
    simp
  conv_lhs => arg 1; rw [← hone]
  rw [density_variation_formula P (fun _ => 1) (fun x => w x / c)
    measurable_const hqm (integrable_const _) hiq (fun _ => by norm_num) hq0 (by simp) hqn]
  simp_rw [abs_sub_comm (1 : ℝ)]
  exact reweighted_variation_bound P w a b c ha hab hiw (ae_of_all _ hwb) hmean

#print axioms reweighted_actual_variation

end MSRContracao

namespace MSRContracao

theorem sqrt_exp_half (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have hsq := Real.sq_sqrt (Real.exp_pos x).le
  have hs := Real.sqrt_nonneg (Real.exp x)
  have he := Real.exp_pos (x / 2)
  have heq : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  nlinarith

theorem tanh_double_form (x : ℝ) :
    Real.tanh x = (Real.exp x ^ 2 - 1) / (Real.exp x ^ 2 + 1) := by
  rw [Real.tanh_eq,Real.exp_neg]
  field_simp
  <;> ring

theorem tanh_monotone (x y : ℝ) (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [tanh_double_form,tanh_double_form]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he := Real.exp_le_exp.mpr hxy
  have hp : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp y + Real.exp x) :=
    mul_nonneg (sub_nonneg.mpr he) (by positivity)
  nlinarith

theorem exponential_root_ratio (L : ℝ) :
    (Real.sqrt 1 - Real.sqrt (Real.exp (-L))) /
      (Real.sqrt 1 + Real.sqrt (Real.exp (-L))) = Real.tanh (L / 4) := by
  rw [Real.sqrt_one,sqrt_exp_half,tanh_double_form]
  have he : Real.exp (-L / 2) * Real.exp (L / 4) ^ 2 = 1 := by
    rw [pow_two,← Real.exp_add,← Real.exp_add]
    convert Real.exp_zero using 1 <;> congr 1 <;> ring
  apply (div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt (by positivity))).mpr
  nlinarith

theorem log_oscillation_variation {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (w : X → ℝ) (hw : Measurable w)
    (L c : ℝ) (hL : 0 ≤ L)
    (hwb : ∀ x, Real.exp (-L) ≤ w x ∧ w x ≤ 1)
    (hmean : ∫ x, w x ∂P = c) :
    variation P (densityLaw P (fun x => w x / c)) ≤ Real.tanh (L / 4) := by
  rcases hL.eq_or_lt with hz | hLp
  · have hL0 : L = 0 := hz.symm
    have hw1 : w = fun _ => 1 := by
      funext x
      have hh := hwb x
      simp only [hL0,neg_zero,Real.exp_zero] at hh
      exact le_antisymm hh.2 hh.1
    have hc : c = 1 := by simpa [hw1] using hmean.symm
    rw [hw1,hc,hL0]
    simp [densityLaw,variation]
  · have ha := Real.exp_pos (-L)
    have hab : Real.exp (-L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h := reweighted_actual_variation P w hw _ 1 c ha hab hwb hmean
    rw [exponential_root_ratio L] at h
    exact h

#print axioms sqrt_exp_half
#print axioms tanh_double_form
#print axioms tanh_monotone
#print axioms exponential_root_ratio
#print axioms log_oscillation_variation

end MSRContracao

namespace MSRContracao

theorem density_tilt_identity {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p w : X → ℝ) (hpm : Measurable p) (hwm : Measurable w)
    (hp0 : ∀ x, 0 ≤ p x) (hw0 : ∀ x, 0 ≤ w x) (c : ℝ) (hc : 0 < c) :
    densityLaw (densityLaw ρ p) (fun x => w x / c) =
      densityLaw ρ (fun x => p x * w x / c) := by
  have hdiv : Measurable (fun x => w x / c) := hwm.div measurable_const
  unfold densityLaw
  rw [← withDensity_mul ρ hpm.ennreal_ofReal hdiv.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (p x) * ENNReal.ofReal (w x / c) = ENNReal.ofReal (p x * w x / c)
  rw [← ENNReal.ofReal_mul (hp0 x)]
  congr 1
  ring

theorem normalized_density_rows_logosc {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q w : X → ℝ)
    (hpm : Measurable p) (hqm : Measurable q) (hwm : Measurable w)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpn : ∫ x, p x ∂ρ = 1) (hqn : ∫ x, q x ∂ρ = 1)
    (c L : ℝ) (hc : 0 < c) (hL : 0 ≤ L)
    (hwb : ∀ x, Real.exp (-L) ≤ w x ∧ w x ≤ 1)
    (hratio : ∀ᵐ x ∂ρ, q x = p x * w x / c) :
    variation (densityLaw ρ p) (densityLaw ρ q) ≤ Real.tanh (L / 4) := by
  let P := densityLaw ρ p
  letI : IsProbabilityMeasure P := density_law_probability ρ p hp hp0 hpn
  have hw0 : ∀ x, 0 ≤ w x := fun x => (Real.exp_pos _).le.trans (hwb x).1
  have hiw := bounded_integrable P w hwm hw0 (fun x => (hwb x).2)
  have hiq := hiw.div_const c
  have hlaw : densityLaw P (fun x => w x / c) = densityLaw ρ q := by
    rw [density_tilt_identity ρ p w hpm hwm hp0 hw0 c hc]
    unfold densityLaw
    exact withDensity_congr_ae (hratio.mono fun x hx => congrArg ENNReal.ofReal hx.symm)
  have hn : ∫ x, w x / c ∂P = 1 := by
    have he := density_law_event P (fun x => w x / c) hiq
      (fun x => div_nonneg (hw0 x) hc.le) univ MeasurableSet.univ
    rw [hlaw] at he
    haveI := density_law_probability ρ q hq hq0 hqn
    simpa using he.symm
  have hmean : ∫ x, w x ∂P = c := by
    rw [integral_div] at hn
    exact (div_eq_one_iff_eq (ne_of_gt hc)).mp hn
  have h := log_oscillation_variation P w hwm L c hL hwb hmean
  rw [hlaw] at h
  exact h

#print axioms density_tilt_identity
#print axioms normalized_density_rows_logosc

end MSRContracao

namespace MSRContracao

noncomputable def directionalSquare (x y : ℝ) := max (x - y) 0 ^ 2
noncomputable def directionalIncrement (x x' y : ℝ) := directionalSquare x' y - directionalSquare x y

theorem directional_increment_range (x x' y : ℝ)
    (hx0 : 0 ≤ x) (hxx : x ≤ x') (hx1 : x' ≤ 1) (hy0 : 0 ≤ y) :
    0 ≤ directionalIncrement x x' y ∧ directionalIncrement x x' y ≤ 1 := by
  have hxp : 0 ≤ x' := hx0.trans hxx
  have hsq : x' ^ 2 - x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hxp (sub_nonneg.mpr hx1),sq_nonneg x]
  have hinc : 0 ≤ directionalIncrement x x' y ∧
      directionalIncrement x x' y ≤ x' ^ 2 - x ^ 2 := by
    unfold directionalIncrement directionalSquare
    by_cases hyx : y ≤ x
    · rw [max_eq_left (by linarith : 0 ≤ x' - y),max_eq_left (by linarith : 0 ≤ x - y)]
      have hp := mul_nonneg (sub_nonneg.mpr hxx) (show 0 ≤ x' + x - 2 * y by linarith)
      have hq := mul_nonneg hy0 (sub_nonneg.mpr hxx)
      constructor <;> nlinarith
    · rw [max_eq_right (by linarith : x - y ≤ 0)]
      by_cases hyxp : y ≤ x'
      · rw [max_eq_left (sub_nonneg.mpr hyxp)]
        have hp := mul_nonneg (show 0 ≤ y - x by linarith)
          (show 0 ≤ 2 * x' - y - x by linarith)
        have hq := mul_nonneg hx0 (sub_nonneg.mpr hxx)
        constructor <;> nlinarith [sq_nonneg (x' - y)]
      · rw [max_eq_right (by linarith : x' - y ≤ 0)]
        have hp := mul_nonneg (sub_nonneg.mpr hxx) (add_nonneg hxp hx0)
        constructor <;> nlinarith
  exact ⟨hinc.1,hinc.2.trans hsq⟩

theorem transition_tilt_bounds (β x x' y : ℝ) (hβ : 0 ≤ β)
    (hx0 : 0 ≤ x) (hxx : x ≤ x') (hx1 : x' ≤ 1) (hy0 : 0 ≤ y) :
    Real.exp (-(5 * β)) ≤ Real.exp (-5 * β * directionalIncrement x x' y) ∧
      Real.exp (-5 * β * directionalIncrement x x' y) ≤ 1 := by
  have hd := directional_increment_range x x' y hx0 hxx hx1 hy0
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ (sub_nonneg.mpr hd.2)]
  · apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hβ hd.1]

theorem initial_absolute_range (u0 u1 y : ℝ) (hu : u0 ≤ u1) :
    -(u1-u0) ≤ |u1-y| - |u0-y| ∧ |u1-y| - |u0-y| ≤ u1-u0 := by
  have h := abs_abs_sub_abs_le_abs_sub (u1-y) (u0-y)
  rw [show (u1-y)-(u0-y)=u1-u0 by ring,abs_of_nonneg (sub_nonneg.mpr hu)] at h
  exact abs_le.mp h

theorem initial_tilt_bounds (β u0 u1 y : ℝ) (hβ : 0 ≤ β) (hu : u0 ≤ u1) :
    Real.exp (-(20 * β * (u1-u0))) ≤
      Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0)) ∧
    Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0)) ≤ 1 := by
  have hd := initial_absolute_range u0 u1 y hu
  constructor
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hβ (show 0 ≤ u1-u0-(|u1-y|-|u0-y|) by linarith)]
  · apply Real.exp_le_one_iff.mpr
    nlinarith [mul_nonneg hβ (show 0 ≤ |u1-y|-|u0-y|+(u1-u0) by linarith)]

#print axioms directional_increment_range
#print axioms transition_tilt_bounds
#print axioms initial_absolute_range
#print axioms initial_tilt_bounds

end MSRContracao

namespace MSRContracao

noncomputable def clip (x : ℝ) := max 0 (min x 1)
noncomputable def gibbsDensity (β : ℝ) (F N : ℝ → ℝ) (x y : ℝ) :=
  Real.exp (-β * (5 * directionalSquare x y + y)) * F y / N x
noncomputable def sourceDensity (β : ℝ) (F Z : ℝ → ℝ) (u y : ℝ) :=
  Real.exp (-10 * β * |u - y|) * F y / Z u

theorem clip_bounds (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩

theorem clip_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : clip x = x := by
  simp [clip,min_eq_left hx.2,max_eq_right hx.1]

theorem gibbs_density_ratio (β : ℝ) (F N : ℝ → ℝ) (x x' y : ℝ)
    (hN : ∀ x, 0 < N x) :
    gibbsDensity β F N x' y = gibbsDensity β F N x y *
      Real.exp (-5 * β * directionalIncrement x x' y) / (N x' / N x) := by
  have he : Real.exp (-β * (5 * directionalSquare x' y + y)) =
      Real.exp (-β * (5 * directionalSquare x y + y)) *
        Real.exp (-5 * β * directionalIncrement x x' y) := by
    rw [← Real.exp_add]
    congr 1
    unfold directionalIncrement
    ring
  unfold gibbsDensity
  rw [he]
  field_simp [ne_of_gt (hN x),ne_of_gt (hN x')]

theorem source_density_ratio (β : ℝ) (F Z : ℝ → ℝ) (u0 u1 y : ℝ)
    (hZ : ∀ u, 0 < Z u) :
    sourceDensity β F Z u1 y = sourceDensity β F Z u0 y *
      Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0)) /
        (Real.exp (-10 * β * (u1-u0)) * (Z u1 / Z u0)) := by
  have he : Real.exp (-10 * β * |u1-y|) * Real.exp (-10 * β * (u1-u0)) =
      Real.exp (-10 * β * |u0-y|) *
        Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0)) := by
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold sourceDensity
  have hShift := Real.exp_pos (-10 * β * (u1-u0))
  generalize h0 : Real.exp (-10 * β * |u0-y|) = E0 at *
  generalize h1 : Real.exp (-10 * β * |u1-y|) = E1 at *
  generalize hs : Real.exp (-10 * β * (u1-u0)) = Es at *
  generalize ht : Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0)) = Et at *
  apply (div_eq_div_iff (ne_of_gt (hZ u1))
    (ne_of_gt (mul_pos hShift (div_pos (hZ u1) (hZ u0))))).mpr
  field_simp [ne_of_gt (hZ u0),ne_of_gt (hZ u1)]
  nlinarith [congrArg (fun z => z * F y) he]

#print axioms clip_bounds
#print axioms clip_eq
#print axioms gibbs_density_ratio
#print axioms source_density_ratio

end MSRContracao

namespace MSRContracao

theorem variation_symmetric {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    variation μ ν = variation ν μ := by simp only [variation,inf_comm]

theorem gibbs_rows_variation_bound (ρ : Measure ℝ)
    (hsupport : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : 0 ≤ β) (F N : ℝ → ℝ)
    (hF : ∀ y, 0 < F y) (hN : ∀ x, 0 < N x)
    (hqm : Measurable (Function.uncurry (gibbsDensity β F N)))
    (hqi : ∀ x, Integrable (gibbsDensity β F N x) ρ)
    (hqn : ∀ x, ∫ y, gibbsDensity β F N x y ∂ρ = 1)
    (x x' : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1) :
    variation (densityLaw ρ (gibbsDensity β F N x)) (densityLaw ρ (gibbsDensity β F N x')) ≤
      Real.tanh (5 * β / 4) := by
  have hord (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
      variation (densityLaw ρ (gibbsDensity β F N s)) (densityLaw ρ (gibbsDensity β F N t)) ≤
        Real.tanh (5 * β / 4) := by
    let w := fun y => Real.exp (-5 * β * directionalIncrement s t (clip y))
    have hwm : Measurable w := by unfold w directionalIncrement directionalSquare clip; fun_prop
    have hwb : ∀ y, Real.exp (-(5 * β)) ≤ w y ∧ w y ≤ 1 :=
      fun y => transition_tilt_bounds β s t (clip y) hβ hs.1 hst ht.2 (clip_bounds y).1
    have hp0 (r y : ℝ) : 0 ≤ gibbsDensity β F N r y := by
      unfold gibbsDensity
      exact (div_pos (mul_pos (Real.exp_pos _) (hF y)) (hN r)).le
    have hratio : ∀ᵐ y ∂ρ, gibbsDensity β F N t y =
        gibbsDensity β F N s y * w y / (N t / N s) :=
      hsupport.mono fun y hy => by
        dsimp only [w]
        rw [clip_eq y hy]
        exact gibbs_density_ratio β F N s t y hN
    exact normalized_density_rows_logosc ρ _ _ w
      (Measurable.of_uncurry_left hqm) (Measurable.of_uncurry_left hqm) hwm
      (hqi s) (hqi t) (hp0 s) (hp0 t) (hqn s) (hqn t)
      (N t / N s) (5 * β) (div_pos (hN t) (hN s)) (by positivity) hwb hratio
  rcases le_total x x' with hh | hh
  · exact hord x x' hx hx' hh
  · rw [variation_symmetric]
    exact hord x' x hx' hx hh

theorem source_variation_bound (ρ : Measure ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (F Z : ℝ → ℝ) (hF : ∀ y, 0 < F y) (hZ : ∀ u, 0 < Z u)
    (hqm : ∀ u, Measurable (sourceDensity β F Z u))
    (hqi : ∀ u, Integrable (sourceDensity β F Z u) ρ)
    (hqn : ∀ u, ∫ y, sourceDensity β F Z u y ∂ρ = 1)
    (u0 u1 : ℝ) (hu : u0 ≤ u1) :
    variation (densityLaw ρ (sourceDensity β F Z u0)) (densityLaw ρ (sourceDensity β F Z u1)) ≤
      initialRate β (u1-u0) := by
  let w := fun y => Real.exp (-10 * β * (|u1-y|-|u0-y|) - 10 * β * (u1-u0))
  have hwm : Measurable w := by dsimp [w]; fun_prop
  have hp0 (u y : ℝ) : 0 ≤ sourceDensity β F Z u y := by
    unfold sourceDensity
    exact (div_pos (mul_pos (Real.exp_pos _) (hF y)) (hZ u)).le
  have hr : ∀ᵐ y ∂ρ, sourceDensity β F Z u1 y = sourceDensity β F Z u0 y * w y /
      (Real.exp (-10 * β * (u1-u0)) * (Z u1 / Z u0)) :=
    ae_of_all _ fun y => source_density_ratio β F Z u0 u1 y hZ
  have h := normalized_density_rows_logosc ρ _ _ w
    (hqm u0) (hqm u1) hwm
    (hqi u0) (hqi u1) (hp0 u0) (hp0 u1) (hqn u0) (hqn u1)
    _ (20 * β * (u1-u0)) (mul_pos (Real.exp_pos _) (div_pos (hZ u1) (hZ u0)))
    (by positivity) (fun y => initial_tilt_bounds β u0 u1 y hβ hu) hr
  have he : 20 * β * (u1-u0) / 4 = 5 * β * (u1-u0) := by ring
  simpa only [he,initialRate] using h

#print axioms variation_symmetric
#print axioms gibbs_rows_variation_bound
#print axioms source_variation_bound

end MSRContracao

namespace MSRContracao

noncomputable def clampedGibbsKernel (ρ : Measure ℝ) [SFinite ρ]
    (β : ℝ) (F N : ℝ → ℝ) : Kernel ℝ ℝ :=
  densityKernel ρ (fun x y => gibbsDensity β F N (clip x) y)

set_option maxHeartbeats 1000000 in
theorem clipped_gibbs_measurable (β : ℝ) (F N : ℝ → ℝ)
    (hq : Measurable (Function.uncurry (gibbsDensity β F N))) :
    Measurable (Function.uncurry (fun x y => gibbsDensity β F N (clip x) y)) := by
  have hc : Measurable clip := by unfold clip; fun_prop
  have hpair : Measurable (fun z : ℝ × ℝ => (clip z.1,z.2)) :=
    (hc.comp measurable_fst).prodMk measurable_snd
  simpa only [Function.uncurry_def,Function.comp_def] using hq.comp hpair

theorem clamped_gibbs_markov (ρ : Measure ℝ) [SFinite ρ] (β : ℝ) (F N : ℝ → ℝ)
    (hF : ∀ y, 0 < F y) (hN : ∀ x, 0 < N x)
    (hqm : Measurable (Function.uncurry (gibbsDensity β F N)))
    (hqi : ∀ x, Integrable (gibbsDensity β F N x) ρ)
    (hqn : ∀ x, ∫ y, gibbsDensity β F N x y ∂ρ = 1) :
    IsMarkovKernel (clampedGibbsKernel ρ β F N) := by
  apply density_kernel_markov ρ _ (clipped_gibbs_measurable β F N hqm)
    (fun x y => ?_) (fun x => hqi (clip x)) (fun x => hqn (clip x))
  unfold gibbsDensity
  exact (div_pos (mul_pos (Real.exp_pos _) (hF y)) (hN (clip x))).le

theorem clamped_gibbs_rows_bound (ρ : Measure ℝ) [SFinite ρ]
    (hsupport : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : 0 ≤ β) (F N : ℝ → ℝ)
    (hF : ∀ y, 0 < F y) (hN : ∀ x, 0 < N x)
    (hqm : Measurable (Function.uncurry (gibbsDensity β F N)))
    (hqi : ∀ x, Integrable (gibbsDensity β F N x) ρ)
    (hqn : ∀ x, ∫ y, gibbsDensity β F N x y ∂ρ = 1) (x x' : ℝ) :
    variation (clampedGibbsKernel ρ β F N x) (clampedGibbsKernel ρ β F N x') ≤ transitionRate β := by
  unfold clampedGibbsKernel
  rw [density_kernel_apply ρ _ (clipped_gibbs_measurable β F N hqm) x,
    density_kernel_apply ρ _ (clipped_gibbs_measurable β F N hqm) x']
  exact gibbs_rows_variation_bound ρ hsupport β hβ F N hF hN hqm hqi hqn
    (clip x) (clip x') (clip_bounds x) (clip_bounds x')

theorem clamped_gibbs_agrees (ρ : Measure ℝ) [SFinite ρ]
    (β : ℝ) (F N : ℝ → ℝ)
    (hqm : Measurable (Function.uncurry (gibbsDensity β F N)))
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    clampedGibbsKernel ρ β F N x = densityKernel ρ (gibbsDensity β F N) x := by
  unfold clampedGibbsKernel
  rw [density_kernel_apply ρ _ (clipped_gibbs_measurable β F N hqm) x,
    density_kernel_apply ρ _ hqm x,clip_eq x hx]

theorem explicit_gibbs_chain_bound (ρ : Measure ℝ) [SFinite ρ]
    (hsupport : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : 0 ≤ β) (F N : ℕ → ℝ → ℝ)
    (hF : ∀ n y, 0 < F n y) (hN : ∀ n x, 0 < N n x)
    (hqm : ∀ n, Measurable (Function.uncurry (gibbsDensity β (F n) (N n))))
    (hqi : ∀ n x, Integrable (gibbsDensity β (F n) (N n) x) ρ)
    (hqn : ∀ n x, ∫ y, gibbsDensity β (F n) (N n) x y ∂ρ = 1)
    (F0 Z0 : ℝ → ℝ) (hF0 : ∀ y, 0 < F0 y) (hZ0 : ∀ u, 0 < Z0 u)
    (hpm : ∀ u, Measurable (sourceDensity β F0 Z0 u))
    (hpi : ∀ u, Integrable (sourceDensity β F0 Z0 u) ρ)
    (hpn : ∀ u, ∫ y, sourceDensity β F0 Z0 u y ∂ρ = 1)
    (u0 u1 : ℝ) (hu : u0 ≤ u1) (i : ℕ) :
    variation
      (evolve (fun n => clampedGibbsKernel ρ β (F n) (N n)) (densityLaw ρ (sourceDensity β F0 Z0 u0)) i)
      (evolve (fun n => clampedGibbsKernel ρ β (F n) (N n)) (densityLaw ρ (sourceDensity β F0 Z0 u1)) i) ≤
      initialRate β (u1-u0) * transitionRate β ^ i := by
  have hp0 (u y : ℝ) : 0 ≤ sourceDensity β F0 Z0 u y :=
    (div_pos (mul_pos (Real.exp_pos _) (hF0 y)) (hZ0 u)).le
  letI := density_law_probability ρ _ (hpi u0) (hp0 u0) (hpn u0)
  letI := density_law_probability ρ _ (hpi u1) (hp0 u1) (hpn u1)
  have hK n := clamped_gibbs_markov ρ β (F n) (N n) (hF n) (hN n) (hqm n) (hqi n) (hqn n)
  have hρ : 0 ≤ transitionRate β := by
    unfold transitionRate
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le
  exact iterated_dobrushin _ hK _ _ _ _ hρ
    (fun n x y => clamped_gibbs_rows_bound ρ hsupport β hβ (F n) (N n)
      (hF n) (hN n) (hqm n) (hqi n) (hqn n) x y)
    (source_variation_bound ρ β hβ F0 Z0 hF0 hZ0 hpm hpi hpn u0 u1 hu) i

#print axioms clipped_gibbs_measurable
#print axioms clamped_gibbs_markov
#print axioms clamped_gibbs_rows_bound
#print axioms clamped_gibbs_agrees
#print axioms explicit_gibbs_chain_bound

end MSRContracao

namespace MSRContracao

theorem density_law_supported {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p : X → ℝ) (S : Set X) (hS : ρ S = 0) : densityLaw ρ p S = 0 :=
  withDensity_absolutelyContinuous ρ _ hS

theorem density_kernel_supported {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ρ : Measure Y) [SFinite ρ] (q : X → Y → ℝ)
    (hqm : Measurable (Function.uncurry q)) (S : Set Y) (hS : ρ S = 0) (x : X) :
    densityKernel ρ q x S = 0 := by
  rw [density_kernel_apply ρ q hqm x]
  exact density_law_supported ρ _ S hS

theorem evolve_density_supported (ρ : Measure ℝ) [SFinite ρ]
    (q : ℕ → ℝ → ℝ → ℝ) (hqm : ∀ n, Measurable (Function.uncurry (q n)))
    (p : ℝ → ℝ) (S : Set ℝ) (hSm : MeasurableSet S) (hS : ρ S = 0) (n : ℕ) :
    evolve (fun n => densityKernel ρ (q n)) (densityLaw ρ p) n S = 0 := by
  cases n with
  | zero => exact density_law_supported ρ p S hS
  | succ n =>
    rw [evolve,Measure.bind_apply hSm (densityKernel ρ (q n)).aemeasurable]
    simp_rw [density_kernel_supported ρ (q n) (hqm n) S hS]
    simp

theorem unclipped_evolution_identical (ρ : Measure ℝ) [SFinite ρ]
    (hsupport : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (F N : ℕ → ℝ → ℝ)
    (hqm : ∀ n, Measurable (Function.uncurry (gibbsDensity β (F n) (N n))))
    (p : ℝ → ℝ) (n : ℕ) :
    evolve (fun n => clampedGibbsKernel ρ β (F n) (N n)) (densityLaw ρ p) n =
      evolve (fun n => densityKernel ρ (gibbsDensity β (F n) (N n))) (densityLaw ρ p) n := by
  have hρzero : ρ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    change ρ {y | ¬ y ∈ Icc (0 : ℝ) 1} = 0
    exact ae_iff.mp hsupport
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve,evolve,ih]
    apply Measure.comp_congr
    have hzero := evolve_density_supported ρ _ hqm p _ (measurableSet_Icc.compl) hρzero n
    have hstates : ∀ᵐ x ∂(evolve (fun n => densityKernel ρ (gibbsDensity β (F n) (N n))) (densityLaw ρ p) n),
        x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact hzero
    exact hstates.mono fun x hx => clamped_gibbs_agrees ρ β (F n) (N n) (hqm n) x hx

#print axioms density_law_supported
#print axioms density_kernel_supported
#print axioms evolve_density_supported
#print axioms unclipped_evolution_identical

end MSRContracao

namespace MSRContracao

theorem gibbs_chain_bound (ρ : Measure ℝ) [SFinite ρ]
    (hsupport : ∀ᵐ y ∂ρ, y ∈ Icc (0 : ℝ) 1)
    (β : ℝ) (hβ : 0 ≤ β) (F N : ℕ → ℝ → ℝ)
    (hF : ∀ n y, 0 < F n y) (hN : ∀ n x, 0 < N n x)
    (hqm : ∀ n, Measurable (Function.uncurry (gibbsDensity β (F n) (N n))))
    (hqi : ∀ n x, Integrable (gibbsDensity β (F n) (N n) x) ρ)
    (hqn : ∀ n x, ∫ y, gibbsDensity β (F n) (N n) x y ∂ρ = 1)
    (F0 Z0 : ℝ → ℝ) (hF0 : ∀ y, 0 < F0 y) (hZ0 : ∀ u, 0 < Z0 u)
    (hpm : ∀ u, Measurable (sourceDensity β F0 Z0 u))
    (hpi : ∀ u, Integrable (sourceDensity β F0 Z0 u) ρ)
    (hpn : ∀ u, ∫ y, sourceDensity β F0 Z0 u y ∂ρ = 1)
    (u0 u1 : ℝ) (hu : u0 ≤ u1) (i : ℕ) :
    variation
      (evolve (fun n => densityKernel ρ (gibbsDensity β (F n) (N n))) (densityLaw ρ (sourceDensity β F0 Z0 u0)) i)
      (evolve (fun n => densityKernel ρ (gibbsDensity β (F n) (N n))) (densityLaw ρ (sourceDensity β F0 Z0 u1)) i) ≤
      initialRate β (u1-u0) * transitionRate β ^ i := by
  have h := explicit_gibbs_chain_bound ρ hsupport β hβ F N hF hN hqm hqi hqn
    F0 Z0 hF0 hZ0 hpm hpi hpn u0 u1 hu i
  rw [unclipped_evolution_identical ρ hsupport β F N hqm (sourceDensity β F0 Z0 u0) i,
    unclipped_evolution_identical ρ hsupport β F N hqm (sourceDensity β F0 Z0 u1) i] at h
  exact h

#print axioms gibbs_chain_bound

end MSRContracao

namespace MSRContracao

theorem bayes_decision_bounds (p q : ℝ) :
    0 ≤ bayesDecision p q ∧ bayesDecision p q ≤ 1 := by
  unfold bayesDecision
  split_ifs <;> norm_num

theorem bayes_attains_maximum {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) (p q : X → ℝ) (hpm : Measurable p) (hqm : Measurable q)
    (hp : Integrable p ρ) (hq : Integrable q ρ)
    (hp0 : ∀ x, 0 ≤ p x) (hq0 : ∀ x, 0 ≤ q x)
    (hpmean : ∫ x, p x ∂ρ = 1) (hqmean : ∫ x, q x ∂ρ = 1) :
    ∃ t : X → ℝ, Measurable t ∧ (∀ x, 0 ≤ t x ∧ t x ≤ 1) ∧
      (∫ x, randomizedSuccess (p x) (q x) (t x) ∂ρ) / 2 =
        (1 + variation (densityLaw ρ p) (densityLaw ρ q)) / 2 ∧
      ∀ s : X → ℝ, Measurable s → (∀ x, 0 ≤ s x) → (∀ x, s x ≤ 1) →
        (∫ x, randomizedSuccess (p x) (q x) (s x) ∂ρ) / 2 ≤
          (∫ x, randomizedSuccess (p x) (q x) (t x) ∂ρ) / 2 := by
  refine ⟨fun x => bayesDecision (p x) (q x), bayes_measurable p q hpm hqm,
    fun x => bayes_decision_bounds (p x) (q x),
    bayes_accuracy_formula ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean, ?_⟩
  intro s hs hs0 hs1
  rw [bayes_accuracy_formula ρ p q hpm hqm hp hq hp0 hq0 hpmean hqmean]
  exact all_randomized_decisions_bound ρ p q s hpm hqm hp hq hs hp0 hq0 hs0 hs1 hpmean hqmean

#print axioms bayes_decision_bounds
#print axioms bayes_attains_maximum

end MSRContracao

namespace MSRContracao

theorem source_with_common_cost (β : ℝ) (V R Z : ℝ → ℝ) (u y : ℝ) :
    sourceDensity β (fun t => Real.exp (-β * V t) * R t) Z u y =
      R y * Real.exp (-β * (V y + 10 * |u-y|)) / Z u := by
  unfold sourceDensity
  have he : Real.exp (-10 * β * |u-y|) * Real.exp (-β * V y) =
      Real.exp (-β * (V y + 10 * |u-y|)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc,he]
  ring

#print axioms source_with_common_cost

end MSRContracao

namespace MSRContracao

theorem continuous_density_kernel_markov (q : ℝ → ℝ → ℝ)
    (hq : Continuous (Function.uncurry q)) (hq0 : ∀ x y, 0 ≤ q x y)
    (hqn : ∀ x, ∫ y, q x y ∂(volume.restrict (Icc (0 : ℝ) 1)) = 1) :
    IsMarkovKernel (densityKernel (volume.restrict (Icc (0 : ℝ) 1)) q) := by
  apply density_kernel_markov _ q hq.measurable hq0 _ hqn
  intro x
  exact (hq.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc

#print axioms continuous_density_kernel_markov

end MSRContracao
