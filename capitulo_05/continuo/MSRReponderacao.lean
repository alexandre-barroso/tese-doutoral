import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory

namespace MSRReponderacao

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

end MSRReponderacao
