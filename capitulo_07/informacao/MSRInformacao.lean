import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory

namespace MSRInformacao

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]

theorem log_ratio_decomposition (p₁ p₀ q₁ q₀ : ℝ)
    (hp₁ : 0 < p₁) (hp₀ : 0 < p₀) (hq₁ : 0 < q₁) (hq₀ : 0 < q₀) :
    Real.log (q₁ / q₀) = Real.log (p₁ / p₀) + Real.log (p₀ / q₀) -
      Real.log (p₁ / q₁) := by
  rw [Real.log_div (ne_of_gt hq₁) (ne_of_gt hq₀),
    Real.log_div (ne_of_gt hp₁) (ne_of_gt hp₀),
    Real.log_div (ne_of_gt hp₀) (ne_of_gt hq₀),
    Real.log_div (ne_of_gt hp₁) (ne_of_gt hq₁)]
  ring

theorem expected_gain_decomposition (μ : Measure Ω) (p₁ p₀ q₁ q₀ : Ω → ℝ)
    (hp : ∀ᵐ w ∂μ, 0 < p₁ w ∧ 0 < p₀ w ∧ 0 < q₁ w ∧ 0 < q₀ w)
    (hI : Integrable (fun w => Real.log (p₁ w / p₀ w)) μ)
    (hK₀ : Integrable (fun w => Real.log (p₀ w / q₀ w)) μ)
    (hK₁ : Integrable (fun w => Real.log (p₁ w / q₁ w)) μ) :
    (∫ w, Real.log (q₁ w / q₀ w) ∂μ) =
      (∫ w, Real.log (p₁ w / p₀ w) ∂μ) +
      (∫ w, Real.log (p₀ w / q₀ w) ∂μ) -
      (∫ w, Real.log (p₁ w / q₁ w) ∂μ) := by
  calc
    _ = ∫ w, Real.log (p₁ w / p₀ w) + Real.log (p₀ w / q₀ w) -
        Real.log (p₁ w / q₁ w) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with w hw
      exact log_ratio_decomposition _ _ _ _ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
    _ = _ := by
      calc
        _ = (∫ w, Real.log (p₁ w / p₀ w) + Real.log (p₀ w / q₀ w) ∂μ) -
            (∫ w, Real.log (p₁ w / q₁ w) ∂μ) := by
          simpa only [Pi.add_apply] using integral_sub (hI.add hK₀) hK₁
        _ = _ := by rw [integral_add hI hK₀]

theorem loss_decomposition (μ : Measure Ω) (p q : Ω → ℝ)
    (hp : ∀ᵐ w ∂μ, 0 < p w ∧ 0 < q w)
    (hH : Integrable (fun w => -Real.log (p w)) μ)
    (hK : Integrable (fun w => Real.log (p w / q w)) μ) :
    (∫ w, -Real.log (q w) ∂μ) =
      (∫ w, -Real.log (p w) ∂μ) + (∫ w, Real.log (p w / q w) ∂μ) := by
  calc
    _ = ∫ w, -Real.log (p w) + Real.log (p w / q w) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hp] with w hw
      rw [Real.log_div (ne_of_gt hw.1) (ne_of_gt hw.2)]
      ring
    _ = _ := integral_add hH hK

theorem gibbs_pointwise (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p ≠ 0 → 0 < q) : - (p * Real.log (p / q)) ≤ q - p := by
  by_cases hz : p = 0
  · simpa [hz] using hq
  have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hz)
  have hq' : 0 < q := hs hz
  have hl := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq' hp')) hp
  rw [Real.log_div (ne_of_gt hq') hz] at hl
  rw [Real.log_div hz (ne_of_gt hq')]
  have he : p * (q / p - 1) = q - p := by field_simp
  rw [he] at hl
  nlinarith

theorem relative_entropy_nonnegative (μ : Measure Ω) (p q : Ω → ℝ)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hnp : (∫ w, p w ∂μ) = 1) (hnq : (∫ w, q w ∂μ) = 1)
    (hs : ∀ᵐ w ∂μ, 0 ≤ p w ∧ 0 ≤ q w ∧ (p w ≠ 0 → 0 < q w))
    (hK : Integrable (fun w => p w * Real.log (p w / q w)) μ) :
    0 ≤ ∫ w, p w * Real.log (p w / q w) ∂μ := by
  have hle := integral_mono_ae hK.neg (hq.sub hp) (by
    filter_upwards [hs] with w hw
    exact gibbs_pointwise _ _ hw.1 hw.2.1 hw.2.2)
  change (∫ w, -(p w * Real.log (p w / q w)) ∂μ) ≤ (∫ w, q w - p w ∂μ) at hle
  rw [integral_neg, integral_sub hq hp, hnq, hnp] at hle
  linarith

theorem class_risk_infimum {H : Type*} (μ : Measure Ω) (p : Ω → ℝ)
    (q : H → Ω → ℝ) (e : ℝ)
    (hp : ∀ h, ∀ᵐ w ∂μ, 0 < p w ∧ 0 < q h w)
    (hH : Integrable (fun w => -Real.log (p w)) μ)
    (hK : ∀ h, Integrable (fun w => Real.log (p w / q h w)) μ)
    (he : IsGLB (Set.range (fun h => ∫ w, Real.log (p w / q h w) ∂μ)) e) :
    IsGLB (Set.range (fun h => ∫ w, -Real.log (q h w) ∂μ))
      ((∫ w, -Real.log (p w) ∂μ) + e) := by
  have hr : ∀ h, (∫ w, -Real.log (q h w) ∂μ) =
      (∫ w, -Real.log (p w) ∂μ) + (∫ w, Real.log (p w / q h w) ∂μ) := by
    intro h
    exact loss_decomposition μ p (q h) (hp h) hH (hK h)
  constructor
  · rintro z ⟨h, rfl⟩
    change (∫ w, -Real.log (p w) ∂μ) + e ≤ ∫ w, -Real.log (q h w) ∂μ
    rw [hr h]
    have hh : e ≤ ∫ w, Real.log (p w / q h w) ∂μ := he.1 ⟨h, rfl⟩
    linarith
  · intro b hb
    have hbe : b - (∫ w, -Real.log (p w) ∂μ) ∈
        lowerBounds (Set.range (fun h => ∫ w, Real.log (p w / q h w) ∂μ)) := by
      rintro z ⟨h, rfl⟩
      have hh := hb ⟨h, rfl⟩
      change b ≤ ∫ w, -Real.log (q h w) ∂μ at hh
      rw [hr h] at hh
      change b - (∫ w, -Real.log (p w) ∂μ) ≤ ∫ w, Real.log (p w / q h w) ∂μ
      linarith
    have hh := he.2 hbe
    linarith

theorem entropy_difference_as_information (μ : Measure Ω) (p₁ p₀ : Ω → ℝ)
    (hp : ∀ᵐ w ∂μ, 0 < p₁ w ∧ 0 < p₀ w)
    (h₁ : Integrable (fun w => Real.log (p₁ w)) μ)
    (h₀ : Integrable (fun w => Real.log (p₀ w)) μ) :
    (∫ w, -Real.log (p₀ w) ∂μ) - (∫ w, -Real.log (p₁ w) ∂μ) =
      ∫ w, Real.log (p₁ w / p₀ w) ∂μ := by
  rw [integral_neg, integral_neg]
  have hh : (∫ w, Real.log (p₁ w / p₀ w) ∂μ) =
      ∫ w, Real.log (p₁ w) - Real.log (p₀ w) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hp] with w hw
    exact Real.log_div (ne_of_gt hw.1) (ne_of_gt hw.2)
  rw [hh, integral_sub h₁ h₀]
  ring

theorem information_repertoire_sharing {C : Type*} [Fintype C]
    (π HR HX eR eX : C → ℝ) (LR LX : ℝ) :
    LR - LX = (∑ c, π c * (HR c - HX c)) +
      (∑ c, π c * (eR c - eX c)) +
      ((LR - ∑ c, π c * (HR c + eR c)) -
       (LX - ∑ c, π c * (HX c + eX c))) := by
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

theorem density_coordinate_invariance (q₁ q₀ j : ℝ)
    (hq₁ : 0 < q₁) (hq₀ : 0 < q₀) (hj : 0 < j) :
    Real.log ((q₁ * j) / (q₀ * j)) = Real.log (q₁ / q₀) := by
  congr 1
  field_simp

theorem normalized_marginal (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (f : A × B → ℝ)
    (hf : Integrable f (μ.prod ν)) (hZ : 0 < ∫ z, f z ∂μ.prod ν) :
    (∫ x, (∫ y, f (x,y) ∂ν) / (∫ z, f z ∂μ.prod ν) ∂μ) = 1 := by
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, ← integral_prod f hf]
  exact mul_inv_cancel₀ (ne_of_gt hZ)

omit [MeasurableSpace A] in
theorem common_tail_marginal (ν : Measure B) (f : A → ℝ) (g : A → B → ℝ)
    (hg : ∀ x, (∫ y, g x y ∂ν) = 1) (x : A) :
    (∫ y, f x * g x y ∂ν) = f x := by
  rw [integral_const_mul, hg x, mul_one]

theorem common_tail_normalization (μ : Measure A) (ν : Measure B)
    (f : A → ℝ) (g : A → B → ℝ)
    (hg : ∀ x, (∫ y, g x y ∂ν) = 1)
    (hf : (∫ x, f x ∂μ) = 1) :
    (∫ x, ∫ y, f x * g x y ∂ν ∂μ) = 1 := by
  simp_rw [common_tail_marginal ν f g hg]
  exact hf

theorem common_tail_total_variation (μ : Measure A) (ν : Measure B)
    (f₁ f₀ : A → ℝ) (g : A → B → ℝ)
    (hg₀ : ∀ x y, 0 ≤ g x y)
    (hg₁ : ∀ x, (∫ y, g x y ∂ν) = 1) :
    (∫ x, ∫ y, |f₁ x * g x y - f₀ x * g x y| ∂ν ∂μ) / 2 =
      (∫ x, |f₁ x - f₀ x| ∂μ) / 2 := by
  have h : ∀ x y, |f₁ x * g x y - f₀ x * g x y| = |f₁ x - f₀ x| * g x y := by
    intro x y
    rw [← sub_mul, abs_mul, abs_of_nonneg (hg₀ x y)]
  simp_rw [h, integral_const_mul, hg₁, mul_one]

theorem common_tail_posterior (f₁ f₀ g : ℝ)
    (hs : f₀ + f₁ ≠ 0) (hg : g ≠ 0) :
    f₁ * g / (f₀ * g + f₁ * g) = f₁ / (f₀ + f₁) := by
  rw [← add_mul]
  field_simp

theorem common_tail_functional (μ : Measure A) (ν : Measure B)
    (f₁ f₀ : A → ℝ) (g : A → B → ℝ) (Φ : ℝ → ℝ)
    (hs : ∀ x, f₀ x + f₁ x ≠ 0)
    (hg : ∀ x y, g x y ≠ 0)
    (hgn : ∀ x, (∫ y, g x y ∂ν) = 1) :
    (∫ x, ∫ y, ((f₀ x + f₁ x) / 2) * g x y *
      Φ (f₁ x * g x y / (f₀ x * g x y + f₁ x * g x y)) ∂ν ∂μ) =
    (∫ x, ((f₀ x + f₁ x) / 2) * Φ (f₁ x / (f₀ x + f₁ x)) ∂μ) := by
  simp_rw [common_tail_posterior _ _ _ (hs _) (hg _ _)]
  have h : ∀ x y, ((f₀ x + f₁ x) / 2) * g x y *
      Φ (f₁ x / (f₀ x + f₁ x)) =
      (((f₀ x + f₁ x) / 2) * Φ (f₁ x / (f₀ x + f₁ x))) * g x y := by
    intros
    ring
  simp_rw [h, integral_const_mul, hgn, mul_one]

theorem marginal_integrable (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f : A × B → ℝ) (hf : Integrable f (μ.prod ν)) (Z : ℝ) :
    Integrable (fun x => (∫ y, f (x,y) ∂ν)/Z) μ :=
  hf.integral_prod_left.div_const Z

theorem marginal_aemeasurable (μ : Measure A) (ν : Measure B) [SFinite ν]
    (f : A × B → ℝ) (hf : Integrable f (μ.prod ν)) (Z : ℝ) :
    AEStronglyMeasurable (fun x => (∫ y, f (x,y) ∂ν)/Z) μ :=
  (marginal_integrable μ ν f hf Z).aestronglyMeasurable

noncomputable def densityLaw (μ : Measure Ω) (f : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (f x))

theorem density_law_event (μ : Measure Ω) (f : Ω → ℝ) (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (S : Set Ω) (hS : MeasurableSet S) :
    densityLaw μ f S=ENNReal.ofReal (∫ x in S, f x ∂μ) := by
  unfold densityLaw
  rw [withDensity_apply _ hS]
  exact (ofReal_integral_eq_lintegral_ofReal (hf.mono_measure Measure.restrict_le_self)
    (ae_of_all _ hn)).symm

theorem density_law_probability (μ : Measure Ω) (f : Ω → ℝ) (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x ∂μ)=1) : IsProbabilityMeasure (densityLaw μ f) := by
  constructor
  rw [density_law_event μ f hf hn Set.univ MeasurableSet.univ]
  simpa using congrArg ENNReal.ofReal hm

theorem normalized_marginal_laws (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (f : A × B → ℝ)
    (hf : Integrable f (μ.prod ν)) (hn : ∀ z, 0 ≤ f z)
    (hZ : 0 < ∫ z, f z ∂μ.prod ν) :
    IsProbabilityMeasure (densityLaw (μ.prod ν) (fun z => f z/(∫ z, f z ∂μ.prod ν))) ∧
    IsProbabilityMeasure (densityLaw μ (fun x => (∫ y, f (x,y) ∂ν)/(∫ z, f z ∂μ.prod ν))) := by
  have hpos : (∫ z, f z ∂μ.prod ν) ≠ 0 := ne_of_gt hZ
  constructor
  · apply density_law_probability _ _ (hf.div_const _)
      (fun z => div_nonneg (hn z) hZ.le)
    simp only [div_eq_mul_inv,integral_mul_const]
    exact mul_inv_cancel₀ hpos
  · exact density_law_probability _ _ (marginal_integrable μ ν f hf _)
      (fun x => div_nonneg (integral_nonneg (fun y => hn (x,y))) hZ.le)
      (normalized_marginal μ ν f hf hZ)

theorem marginal_event_integral (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (f : A × B → ℝ)
    (hf : Integrable f (μ.prod ν)) (Z : ℝ) (S : Set A) (hS : MeasurableSet S) :
    (∫ z in Prod.fst ⁻¹' S, f z/Z ∂μ.prod ν)=
      ∫ x in S, (∫ y, f (x,y) ∂ν)/Z ∂μ := by
  have hpre := hS.preimage (measurable_fst : Measurable (Prod.fst : A × B → A))
  rw [← integral_indicator hpre,← integral_indicator hS,
    integral_prod _ ((hf.div_const Z).indicator hpre)]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    by_cases hx : x ∈ S
    · simp [Set.indicator,hx,div_eq_mul_inv,integral_mul_const]
    · simp [Set.indicator,hx])

theorem joint_projection_is_marginal (μ : Measure A) (ν : Measure B)
    [SFinite μ] [SFinite ν] (f : A × B → ℝ)
    (hf : Integrable f (μ.prod ν)) (hn : ∀ z, 0 ≤ f z)
    (hZ : 0 < ∫ z, f z ∂μ.prod ν) :
    (densityLaw (μ.prod ν) (fun z => f z/(∫ z, f z ∂μ.prod ν))).map Prod.fst =
      densityLaw μ (fun x => (∫ y, f (x,y) ∂ν)/(∫ z, f z ∂μ.prod ν)) := by
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply measurable_fst hS,
    density_law_event _ _ (hf.div_const _) (fun z => div_nonneg (hn z) hZ.le) _
      (hS.preimage measurable_fst),
    density_law_event _ _ (marginal_integrable μ ν f hf _)
      (fun x => div_nonneg (integral_nonneg (fun y => hn (x,y))) hZ.le) _ hS,
    marginal_event_integral μ ν f hf _ S hS]

#print axioms log_ratio_decomposition
#print axioms expected_gain_decomposition
#print axioms loss_decomposition
#print axioms gibbs_pointwise
#print axioms relative_entropy_nonnegative
#print axioms class_risk_infimum
#print axioms entropy_difference_as_information
#print axioms information_repertoire_sharing
#print axioms density_coordinate_invariance
#print axioms normalized_marginal
#print axioms common_tail_marginal
#print axioms common_tail_normalization
#print axioms common_tail_total_variation
#print axioms common_tail_posterior
#print axioms common_tail_functional

#print axioms marginal_integrable
#print axioms marginal_aemeasurable
#print axioms density_law_event
#print axioms density_law_probability
#print axioms normalized_marginal_laws
#print axioms marginal_event_integral
#print axioms joint_projection_is_marginal

end MSRInformacao
