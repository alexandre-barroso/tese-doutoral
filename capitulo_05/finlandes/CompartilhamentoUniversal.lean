import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped NNReal

namespace FinnishSharing

noncomputable def frontier (x : ℝ) : ℝ := 2 * x / (1 + x)

def polynomial (a b c : ℝ) : ℝ := c ^ 2 - (a + 1 - b) * c - a * (1 - b)

noncomputable def ceiling (a b : ℝ) : ℝ :=
  (a + 1 - b + Real.sqrt ((a + 1 - b) ^ 2 + 4 * a * (1 - b))) / 2

theorem tangent_gap (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    frontier u + 2 / (1 + u) ^ 2 * (x - u) - frontier x =
      2 * (x - u) ^ 2 / ((1 + x) * (1 + u) ^ 2) := by
  unfold frontier
  have hxx : 1 + x ≠ 0 := by positivity
  have huu : 1 + u ≠ 0 := by positivity
  field_simp
  <;> ring

theorem frontier_below_tangent (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) :
    frontier x ≤ frontier u + 2 / (1 + u) ^ 2 * (x - u) := by
  have h := tangent_gap x u hx hu
  have hn : 0 ≤ 2 * (x - u) ^ 2 / ((1 + x) * (1 + u) ^ 2) := by positivity
  linarith

theorem ceiling_root (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    polynomial a b (ceiling a b) = 0 := by
  have hd : 0 ≤ (a + 1 - b) ^ 2 + 4 * a * (1 - b) := by positivity
  have hs := Real.sq_sqrt hd
  unfold polynomial ceiling
  nlinarith

theorem ceiling_above_linear (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    a + 1 - b < ceiling a b := by
  have hd : 0 ≤ (a + 1 - b) ^ 2 + 4 * a * (1 - b) := by positivity
  have hs := Real.sq_sqrt hd
  have hp := Real.sqrt_nonneg ((a + 1 - b) ^ 2 + 4 * a * (1 - b))
  unfold ceiling
  nlinarith [mul_pos ha (sub_pos.mpr hb)]

theorem ceiling_above_a (a b : ℝ) (ha : 0 < a) (hb : b < 1) :
    a < ceiling a b := by
  have h := ceiling_above_linear a b ha hb
  linarith

theorem negative_polynomial_below_ceiling (a b c : ℝ)
    (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c) (hp : polynomial a b c < 0) :
    c < ceiling a b := by
  have hr := ceiling_root a b ha hb
  have hlin := ceiling_above_linear a b ha hb
  by_contra hn
  have hge : ceiling a b ≤ c := le_of_not_gt hn
  have hprod : 0 ≤ (c - ceiling a b) * (c + ceiling a b - (a + 1 - b)) :=
    mul_nonneg (sub_nonneg.mpr hge) (by linarith)
  unfold polynomial at hp hr
  nlinarith

theorem ceiling_below_one (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : b < 1) (hab : frontier a < b) : ceiling a b < 1 := by
  have hr := ceiling_root a b ha hb
  have hlin := ceiling_above_linear a b ha hb
  have hm : 0 < (b - frontier a) * (1 + a) := mul_pos (sub_pos.mpr hab) (by positivity)
  have hid : (b - frontier a) * (1 + a) = polynomial a b 1 := by
    unfold frontier polynomial
    field_simp
    <;> ring
  rw [hid] at hm
  by_contra hn
  have hg : 1 ≤ ceiling a b := le_of_not_gt hn
  have hprod : 0 ≤ (ceiling a b - 1) * (ceiling a b + 1 - (a + 1 - b)) :=
    mul_nonneg (sub_nonneg.mpr hg) (by linarith)
  unfold polynomial at hr hm
  nlinarith

theorem envelope_implies_negative_polynomial (a b c : ℝ)
    (ha : 0 < a) (hc : 0 < c)
    (h : b < 1 - c + 2 * a * c / (a + c)) : polynomial a b c < 0 := by
  have hden : 0 < a + c := add_pos ha hc
  have hp := mul_pos (sub_pos.mpr h) hden
  have hid : (1 - c + 2 * a * c / (a + c) - b) * (a + c) =
      -polynomial a b c := by
    unfold polynomial
    field_simp
    <;> ring
  rw [hid] at hp
  linarith

theorem common_mass_bound_from_envelope (a b c : ℝ)
    (ha : 0 < a) (hb : b < 1) (hc : 0 ≤ c)
    (h : c ≤ a ∨ b < 1 - c + 2 * a * c / (a + c)) : c < ceiling a b := by
  rcases h with h | h
  · exact h.trans_lt (ceiling_above_a a b ha hb)
  · by_cases hz : c = 0
    · rw [hz]
      exact ha.trans (ceiling_above_a a b ha hb)
    · exact negative_polynomial_below_ceiling a b c ha hb hc
        (envelope_implies_negative_polynomial a b c ha (lt_of_le_of_ne hc (Ne.symm hz)) h)

#print axioms tangent_gap
#print axioms frontier_below_tangent
#print axioms ceiling_root
#print axioms ceiling_above_linear
#print axioms ceiling_above_a
#print axioms negative_polynomial_below_ceiling
#print axioms ceiling_below_one
#print axioms envelope_implies_negative_polynomial
#print axioms common_mass_bound_from_envelope

end FinnishSharing



namespace FinnishSharing

noncomputable def low (e : ℝ) := 2 * e / (1 + 2 * e)
noncomputable def high (e : ℝ) := (1 + e) ^ 2 / (1 + 4 * e + e ^ 2)
noncomputable def tilt (h e : ℝ) := e * (e - 1) * (1 + h)
noncomputable def drift (h e : ℝ) := e ^ 2 * (1 + h) - e * h
noncomputable def coefX (h e : ℝ) := (1 - drift h e) * low e + 1 + drift h e
noncomputable def coefY (a h e : ℝ) := (1 - drift h e) * (a - low e)
noncomputable def coefU (h e : ℝ) := (2 - tilt h e) * low e + tilt h e
noncomputable def coefV (a h e : ℝ) := (2 - tilt h e) * (a - low e)
noncomputable def coefK (h e : ℝ) := high e * coefX h e - coefU h e
noncomputable def coefL (a b h e : ℝ) :=
  coefV a h e + high e * coefX h e - high e * coefY a h e - b * coefX h e
noncomputable def coefM (a b h e : ℝ) := (high e - b) * coefY a h e
noncomputable def commonWeight (a b h e : ℝ) :=
  (coefL a b h e + Real.sqrt ((coefL a b h e) ^ 2 +
    4 * coefK h e * coefM a b h e)) / (2 * coefK h e)
noncomputable def commonFirst (a b h e : ℝ) :=
  low e + (a - low e) / commonWeight a b h e
noncomputable def amplitude (a b h e : ℝ) :=
  2 * commonFirst a b h e / (1 - commonFirst a b h e) - e * (2 + h)
noncomputable def responseR (A h e : ℝ) := (A + e * (2 + h)) / (2 + A + e * (2 + h))
noncomputable def responseS (A h e : ℝ) :=
  (A + e + e ^ 2 * (1 + h)) / (1 + A + 2 * e + e ^ 2 * (1 + h))

theorem coefficients_zero (a b h : ℝ) :
    coefK h 0 = 1 ∧ coefL a b h 0 = a + 1 - b ∧ coefM a b h 0 = a * (1 - b) := by
  simp [coefK, coefL, coefM, coefV, coefU, coefX, coefY, high, low, drift, tilt]
  constructor <;> ring

theorem commonWeight_zero (a b h : ℝ) : commonWeight a b h 0 = ceiling a b := by
  unfold commonWeight
  rw [(coefficients_zero a b h).1, (coefficients_zero a b h).2.1,
    (coefficients_zero a b h).2.2]
  simp [ceiling, mul_assoc]

theorem commonFirst_zero (a b h : ℝ) : commonFirst a b h 0 = a / ceiling a b := by
  simp [commonFirst, low, commonWeight_zero]

theorem amplitude_zero (a b h : ℝ) (ha : 0 < a) (hb : b < 1) :
    amplitude a b h 0 = 2 * a / (ceiling a b - a) := by
  have hc : ceiling a b ≠ 0 := ne_of_gt (ha.trans (ceiling_above_a a b ha hb))
  have hca : ceiling a b - a ≠ 0 := ne_of_gt (sub_pos.mpr (ceiling_above_a a b ha hb))
  simp only [amplitude, commonFirst_zero, zero_mul, sub_zero]
  field_simp
  <;> ring

theorem quadratic_positive_root (K L M : ℝ) (hK : 0 < K) (hM : 0 < M) :
    let c := (L + Real.sqrt (L ^ 2 + 4 * K * M)) / (2 * K)
    0 < c ∧ K * c ^ 2 - L * c - M = 0 := by
  have hd : 0 ≤ L ^ 2 + 4 * K * M := by positivity
  have hs := Real.sq_sqrt hd
  have hsn := Real.sqrt_nonneg (L ^ 2 + 4 * K * M)
  have hnum : 0 < L + Real.sqrt (L ^ 2 + 4 * K * M) := by
    nlinarith [mul_pos hK hM]
  dsimp only
  generalize hz : Real.sqrt (L ^ 2 + 4 * K * M) = z at *
  constructor
  · exact div_pos hnum (by positivity)
  · field_simp [ne_of_gt hK]
    nlinarith

theorem commonWeight_root (a b h e : ℝ)
    (hK : 0 < coefK h e) (hM : 0 < coefM a b h e) :
    0 < commonWeight a b h e ∧
    coefK h e * commonWeight a b h e ^ 2 -
      coefL a b h e * commonWeight a b h e - coefM a b h e = 0 :=
  quadratic_positive_root _ _ _ hK hM

theorem commonWeight_continuous_zero (a b h : ℝ) : ContinuousAt (commonWeight a b h) 0 := by
  unfold commonWeight coefL coefK coefM coefV coefU coefX coefY high low drift tilt
  fun_prop (disch := norm_num)

theorem commonFirst_continuous_zero (a b h : ℝ) (ha : 0 < a) (hb : b < 1) :
    ContinuousAt (commonFirst a b h) 0 := by
  have hc : commonWeight a b h 0 ≠ 0 := by
    rw [commonWeight_zero]
    exact ne_of_gt (ha.trans (ceiling_above_a a b ha hb))
  unfold commonFirst
  have hl : ContinuousAt low (0 : ℝ) := by unfold low; fun_prop (disch := norm_num)
  exact hl.add ((continuousAt_const.sub hl).div (commonWeight_continuous_zero a b h) hc)

theorem amplitude_continuous_zero (a b h : ℝ) (ha : 0 < a) (hb : b < 1) :
    ContinuousAt (amplitude a b h) 0 := by
  have hC := ceiling_above_a a b ha hb
  have hpos := ha.trans hC
  have hd : 1 - commonFirst a b h 0 ≠ 0 := by
    rw [commonFirst_zero]
    have hlt : a / ceiling a b < 1 := (div_lt_one hpos).mpr hC
    linarith
  have hr := commonFirst_continuous_zero a b h ha hb
  unfold amplitude
  exact ((continuousAt_const.mul hr).div (continuousAt_const.sub hr) hd).sub
    (continuousAt_id.mul continuousAt_const)

theorem exact_first_response (R h e : ℝ) (hR : R < 1) :
    responseR (2 * R / (1 - R) - e * (2 + h)) h e = R := by
  have hd : 1 - R ≠ 0 := ne_of_gt (sub_pos.mpr hR)
  unfold responseR
  field_simp
  <;> ring

theorem exact_first_mean (a c l : ℝ) (hc : c ≠ 0) :
    c * (l + (a - l) / c) + (1 - c) * l = a := by
  field_simp
  <;> ring

theorem second_denominator_identity (a c h e : ℝ) (hc : c ≠ 0)
    (hR : low e + (a - low e) / c ≠ 1) :
    let R := low e + (a - low e) / c
    let A := 2 * R / (1 - R) - e * (2 + h)
    coefX h e * c + coefY a h e =
      c * (1 - R) * (1 + A + 2 * e + e ^ 2 * (1 + h)) := by
  dsimp only
  unfold coefX coefY drift
  have hrel : c * (low e + (a - low e) / c) = c * low e + a - low e := by
    field_simp
    <;> ring
  generalize hq : low e + (a - low e) / c = q at *
  have hd : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hR)
  have haeq : a = c * q - c * low e + low e := by linarith
  rw [haeq]
  field_simp [hd]
  <;> ring

theorem second_response_identity (a c h e : ℝ) (hc : c ≠ 0)
    (hR : low e + (a - low e) / c ≠ 1)
    (hd : coefX h e * c + coefY a h e ≠ 0) :
    let R := low e + (a - low e) / c
    responseS (2 * R / (1 - R) - e * (2 + h)) h e =
      (coefU h e * c + coefV a h e) / (coefX h e * c + coefY a h e) := by
  dsimp only
  have hz : 1 - (low e + (a - low e) / c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hR)
  have hdi := second_denominator_identity a c h e hc hR
  dsimp only at hdi
  have hsden : 1 + (2 * (low e + (a - low e) / c) /
      (1 - (low e + (a - low e) / c)) - e * (2 + h)) +
      2 * e + e ^ 2 * (1 + h) ≠ 0 := by
    intro hn
    rw [hn, mul_zero] at hdi
    exact hd hdi
  apply (div_eq_div_iff hsden hd).mpr
  unfold coefU coefV tilt
  unfold coefX coefY drift
  have hrel : c * (low e + (a - low e) / c) = c * low e + a - low e := by
    field_simp
    <;> ring
  generalize hq : low e + (a - low e) / c = q at *
  have haeq : a = c * q - c * low e + low e := by linarith
  rw [haeq]
  field_simp [hz]
  <;> ring

theorem second_mean_identity (a b c h e : ℝ)
    (hd : coefX h e * c + coefY a h e ≠ 0)
    (hp : coefK h e * c ^ 2 - coefL a b h e * c - coefM a b h e = 0) :
    c * ((coefU h e * c + coefV a h e) / (coefX h e * c + coefY a h e)) +
      (1 - c) * high e = b := by
  apply (mul_right_inj' hd).mp
  field_simp
  unfold coefK coefL coefM at hp
  nlinarith [hp]

open Filter Set Topology

theorem exact_means_near_zero (a b : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hb : b < 1) (hab : frontier a < b) :
    ∃ h : ℝ, 0 < h ∧ h < 1 ∧
      ∀ᶠ e in 𝓝 (0 : ℝ),
        0 < commonWeight a b h e ∧ commonWeight a b h e < 1 ∧
        0 < amplitude a b h e ∧ amplitude a b h e * h < 1 ∧
        0 < commonFirst a b h e ∧ commonFirst a b h e < 1 ∧
        commonWeight a b h e * responseR (amplitude a b h e) h e +
          (1 - commonWeight a b h e) * low e = a ∧
        commonWeight a b h e * responseS (amplitude a b h e) h e +
          (1 - commonWeight a b h e) * high e = b := by
  let C := ceiling a b
  have haC : a < C := ceiling_above_a a b ha hb
  have hC0 : 0 < C := ha.trans haC
  have hC1 : C < 1 := ceiling_below_one a b ha ha1 hb hab
  let A0 := 2 * a / (C - a)
  have hA0 : 0 < A0 := div_pos (by positivity) (sub_pos.mpr haC)
  let h := 1 / (2 * (1 + A0))
  have hh : 0 < h := by dsimp [h]; positivity
  have hh1 : h < 1 := by
    dsimp [h]
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hAh : A0 * h < 1 := by
    dsimp [h]
    rw [mul_one_div]
    apply (div_lt_one (by positivity)).mpr
    linarith
  refine ⟨h, hh, hh1, ?_⟩
  have hcw := commonWeight_continuous_zero a b h
  have hcr := commonFirst_continuous_zero a b h ha hb
  have hca := amplitude_continuous_zero a b h ha hb
  have hr0 : commonFirst a b h 0 ∈ Ioo (0 : ℝ) 1 := by
    rw [commonFirst_zero]
    exact ⟨div_pos ha hC0, (div_lt_one hC0).mpr haC⟩
  have hw : ∀ᶠ e in 𝓝 (0 : ℝ), commonWeight a b h e ∈ Ioo (0 : ℝ) 1 := by
    apply hcw.tendsto.eventually
    rw [commonWeight_zero]
    exact Ioo_mem_nhds hC0 hC1
  have hr : ∀ᶠ e in 𝓝 (0 : ℝ), commonFirst a b h e ∈ Ioo (0 : ℝ) 1 :=
    hcr.tendsto.eventually (Ioo_mem_nhds hr0.1 hr0.2)
  have hAmp0 : amplitude a b h 0 = A0 := amplitude_zero a b h ha hb
  have hA : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < amplitude a b h e := by
    apply hca.tendsto.eventually
    rw [hAmp0]
    exact Ioi_mem_nhds hA0
  have hAmul : ∀ᶠ e in 𝓝 (0 : ℝ), amplitude a b h e * h < 1 := by
    have hm : ContinuousAt (fun e : ℝ => amplitude a b h e * h) 0 :=
      hca.mul continuousAt_const
    have hmem : Iio (1 : ℝ) ∈ 𝓝 (amplitude a b h 0 * h) := by
      rw [hAmp0]
      exact Iio_mem_nhds hAh
    exact hm.tendsto.eventually hmem
  have hKcont : ContinuousAt (coefK h) 0 := by
    unfold coefK coefX coefU drift tilt low high
    fun_prop (disch := norm_num)
  have hMcont : ContinuousAt (coefM a b h) 0 := by
    unfold coefM coefY drift low high
    fun_prop (disch := norm_num)
  have hKe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < coefK h e := by
    apply hKcont.tendsto.eventually
    rw [(coefficients_zero a b h).1]
    exact Ioi_mem_nhds (by norm_num)
  have hMe : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < coefM a b h e := by
    apply hMcont.tendsto.eventually
    rw [(coefficients_zero a b h).2.2]
    exact Ioi_mem_nhds (mul_pos ha (sub_pos.mpr hb))
  have hDcont : ContinuousAt (fun e =>
      1 + amplitude a b h e + 2 * e + e ^ 2 * (1 + h)) 0 := by fun_prop
  have hDe : ∀ᶠ e in 𝓝 (0 : ℝ),
      0 < 1 + amplitude a b h e + 2 * e + e ^ 2 * (1 + h) := by
    apply hDcont.tendsto.eventually
    simp only [hAmp0, mul_zero, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
    exact Ioi_mem_nhds (by linarith)
  filter_upwards [hw, hr, hA, hAmul, hKe, hMe, hDe] with e hwe hre hAe hAe1 hKe hMe hDe
  refine ⟨hwe.1, hwe.2, hAe, hAe1, hre.1, hre.2, ?_, ?_⟩
  · rw [show responseR (amplitude a b h e) h e = commonFirst a b h e from
      exact_first_response _ h e hre.2]
    exact exact_first_mean a _ _ (ne_of_gt hwe.1)
  · have hid := second_denominator_identity a (commonWeight a b h e) h e
      (ne_of_gt hwe.1) (ne_of_lt hre.2)
    have hd : coefX h e * commonWeight a b h e + coefY a h e ≠ 0 := by
      rw [hid]
      exact ne_of_gt (mul_pos (mul_pos hwe.1 (sub_pos.mpr hre.2)) hDe)
    rw [show responseS (amplitude a b h e) h e =
        (coefU h e * commonWeight a b h e + coefV a h e) /
          (coefX h e * commonWeight a b h e + coefY a h e) from
      second_response_identity a _ h e (ne_of_gt hwe.1) (ne_of_lt hre.2) hd]
    exact second_mean_identity a b _ h e hd (commonWeight_root a b h e hKe hMe).2

#print axioms coefficients_zero
#print axioms commonWeight_zero
#print axioms commonFirst_zero
#print axioms amplitude_zero
#print axioms quadratic_positive_root
#print axioms commonWeight_root
#print axioms commonWeight_continuous_zero
#print axioms commonFirst_continuous_zero
#print axioms amplitude_continuous_zero
#print axioms exact_first_response
#print axioms exact_first_mean
#print axioms second_denominator_identity
#print axioms second_response_identity
#print axioms second_mean_identity
#print axioms exact_means_near_zero

end FinnishSharing

namespace FinnishSharing

open MeasureTheory Set Filter

theorem bounded_integrable {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → ℝ)
    (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Integrable f μ := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable ?_
  exact ae_of_all _ fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x

theorem common_measure_envelope {X : Type*} [MeasurableSpace X]
    (μ ν ξ : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hξμ : ξ ≤ μ) (hξν : ξ ≤ ν)
    (r s : X → ℝ) (hr : Measurable r) (hs : Measurable s)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1)
    (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1)
    (hstrict : ∀ x, s x < frontier (r x))
    (a : ℝ) (ha : 0 < a) (hmean : ∫ x, r x ∂μ = a)
    (hc : 0 < ξ.real univ) :
    (∫ x, s x ∂ν) < 1 - ξ.real univ +
      2 * a * ξ.real univ / (a + ξ.real univ) := by
  letI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξμ
  let c := ξ.real univ
  let u := a / c
  have hc' : 0 < c := hc
  have hu : 0 ≤ u := le_of_lt (div_pos ha hc')
  have hir := bounded_integrable μ r hr hr0 hr1
  have his := bounded_integrable ν s hs hs0 hs1
  have hirl := hir.mono_measure hξμ
  have hisl := his.mono_measure hξν
  have hF0 : ∀ x, 0 ≤ frontier (r x) := fun x => by
    unfold frontier
    exact div_nonneg (mul_nonneg (by norm_num) (hr0 x)) (by linarith [hr0 x])
  have hF1 : ∀ x, frontier (r x) ≤ 1 := fun x => by
    unfold frontier
    apply (div_le_one (by linarith [hr0 x])).mpr
    linarith [hr1 x]
  have hFm : Measurable (fun x => frontier (r x)) := by
    unfold frontier
    exact (measurable_const.mul hr).div (measurable_const.add hr)
  have hiF := bounded_integrable ξ _ hFm hF0 hF1
  have hgap : 0 < ∫ x, frontier (r x) - s x ∂ξ := by
    apply (integral_pos_iff_support_of_nonneg
      (fun x => le_of_lt (sub_pos.mpr (hstrict x))) (hiF.sub hisl)).mpr
    have hsupport : Function.support (fun x => frontier (r x) - s x) = univ := by
      ext x
      simp [Function.mem_support, ne_of_gt (sub_pos.mpr (hstrict x))]
    rw [hsupport]
    exact ENNReal.toReal_pos_iff.mp hc |>.1
  rw [integral_sub hiF hisl] at hgap
  have hv : (∫ x, r x ∂ξ) ≤ a := by
    rw [← hmean]
    exact integral_mono_measure hξμ (ae_of_all _ hr0) hir
  have ht := integral_mono hiF
    ((integrable_const (frontier u)).add
      ((hirl.sub (integrable_const u)).const_mul (2 / (1 + u) ^ 2)))
    (fun x => frontier_below_tangent (r x) u (hr0 x) hu)
  have htc : (∫ x, frontier u + 2 / (1 + u) ^ 2 * (r x - u) ∂ξ) =
      c * frontier u + 2 / (1 + u) ^ 2 * ((∫ x, r x ∂ξ) - c * u) := by
    calc
      _ = (∫ _ : X, frontier u ∂ξ) +
          (∫ x, 2 / (1 + u) ^ 2 * (r x - u) ∂ξ) :=
        integral_add (integrable_const _) ((hirl.sub (integrable_const u)).const_mul _)
      _ = _ := by
        rw [integral_const_mul]
        have hsub : (∫ x, r x - u ∂ξ) = (∫ x, r x ∂ξ) - (∫ _ : X, u ∂ξ) :=
          integral_sub hirl (integrable_const u)
        rw [hsub]
        simp [c, smul_eq_mul]
  simp only [Pi.add_apply, Pi.sub_apply] at ht
  rw [htc] at ht
  have hcu : c * u = a := mul_div_cancel₀ a (ne_of_gt hc')
  have hFbound : (∫ x, frontier (r x) ∂ξ) ≤ c * frontier u := by
    have hcoef : 0 ≤ 2 / (1 + u) ^ 2 := by positivity
    have hrem : 2 / (1 + u) ^ 2 * ((∫ x, r x ∂ξ) - c * u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hcoef (by rw [hcu]; linarith)
    linarith
  have hres := integral_mono_measure hξν
    (ae_of_all _ fun x => sub_nonneg.mpr (hs1 x)) ((integrable_const 1).sub his)
  rw [integral_sub (integrable_const _) his,
    integral_sub (integrable_const _) hisl] at hres
  have hid : c * frontier u = 2 * a * c / (a + c) := by
    unfold frontier u
    field_simp
    <;> ring
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_univ_eq_one] at hres
  rw [hid] at hFbound
  change c - (∫ x, s x ∂ξ) ≤ 1 - (∫ x, s x ∂ν) at hres
  change (∫ x, s x ∂ν) < 1 - c + 2 * a * c / (a + c)
  linarith

#print axioms bounded_integrable
#print axioms common_measure_envelope

end FinnishSharing

namespace FinnishSharing

open MeasureTheory Set

noncomputable def variation {X : Type*} [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  1 - (μ ⊓ ν).real univ

theorem common_mass_strict_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r s : X → ℝ) (hr : Measurable r) (hs : Measurable s)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1)
    (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1)
    (hstrict : ∀ x, s x < frontier (r x))
    (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (hmeanr : ∫ x, r x ∂μ = a) (hmeans : ∫ x, s x ∂ν = b) :
    (μ ⊓ ν).real univ < ceiling a b := by
  by_cases hc : (μ ⊓ ν).real univ ≤ a
  · exact hc.trans_lt (ceiling_above_a a b ha hb)
  · have hp : 0 < (μ ⊓ ν).real univ := lt_trans ha (lt_of_not_ge hc)
    apply common_mass_bound_from_envelope a b _ ha hb ENNReal.toReal_nonneg
    right
    rw [← hmeans]
    exact common_measure_envelope μ ν (μ ⊓ ν) inf_le_left inf_le_right
      r s hr hs hr0 hr1 hs0 hs1 hstrict a ha hmeanr hp

theorem all_probability_mixtures_strict_bound {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (r s : X → ℝ) (hr : Measurable r) (hs : Measurable s)
    (hr0 : ∀ x, 0 ≤ r x) (hr1 : ∀ x, r x ≤ 1)
    (hs0 : ∀ x, 0 ≤ s x) (hs1 : ∀ x, s x ≤ 1)
    (hstrict : ∀ x, s x < frontier (r x))
    (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (hmeanr : ∫ x, r x ∂μ = a) (hmeans : ∫ x, s x ∂ν = b) :
    1 - ceiling a b < variation μ ν := by
  have h := common_mass_strict_bound μ ν r s hr hs hr0 hr1 hs0 hs1
    hstrict a b ha hb hmeanr hmeans
  unfold variation
  linarith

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

#print axioms common_mass_strict_bound
#print axioms all_probability_mixtures_strict_bound
#print axioms variation_is_supremum

end FinnishSharing

namespace FinnishSharing

open Filter Set Topology

theorem arbitrarily_close_exact_parameters (a b η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : b < 1) (hab : frontier a < b) (hη : 0 < η) :
    ∃ h e : ℝ, 0 < h ∧ h < 1 ∧ 0 < e ∧ e < 1 ∧
      0 < commonWeight a b h e ∧ commonWeight a b h e < 1 ∧
      ceiling a b - η < commonWeight a b h e ∧
      0 < amplitude a b h e ∧ amplitude a b h e * h < 1 ∧
      commonWeight a b h e * responseR (amplitude a b h e) h e +
        (1 - commonWeight a b h e) * low e = a ∧
      commonWeight a b h e * responseS (amplitude a b h e) h e +
        (1 - commonWeight a b h e) * high e = b := by
  obtain ⟨h, hh, hh1, he⟩ := exact_means_near_zero a b ha ha1 hb hab
  have hclose : ∀ᶠ e in 𝓝 (0 : ℝ), ceiling a b - η < commonWeight a b h e := by
    apply (commonWeight_continuous_zero a b h).tendsto.eventually
    rw [commonWeight_zero]
    exact Ioi_mem_nhds (by linarith)
  have he1 : ∀ᶠ e in 𝓝 (0 : ℝ), e < 1 := Iio_mem_nhds (by norm_num)
  have heall := (he.and (hclose.and he1)).filter_mono
    (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, ⟨hvalid, hcl, he1⟩, hp⟩ := (heall.and hpos).exists
  exact ⟨h, e, hh, hh1, hp, he1, hvalid.1, hvalid.2.1, hcl,
    hvalid.2.2.1, hvalid.2.2.2.1, hvalid.2.2.2.2.2.2.1, hvalid.2.2.2.2.2.2.2⟩

noncomputable def retention (n L q : ℝ) := (n + L * q) / (1 + n + (1 + L) * q)

theorem retention_bounds (n L q : ℝ) (hn : 0 < n) (hL : 0 < L) (hq : 0 < q) :
    0 < retention n L q ∧ retention n L q < 1 := by
  have hd : 0 < 1 + n + (1 + L) * q := by positivity
  unfold retention
  constructor
  · positivity
  · apply (div_lt_one hd).mpr
    nlinarith

theorem frontier_retention (n L q : ℝ) (hn : 0 < n) (hL : 0 < L) (hq : 0 < q) :
    frontier (retention n L q) = 2 * (n + L * q) / (1 + 2 * n + (1 + 2 * L) * q) := by
  have hd : 1 + n + (1 + L) * q ≠ 0 := ne_of_gt (by positivity)
  unfold retention frontier
  field_simp
  <;> ring

theorem retention_strict_frontier (n L qa qb : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hqa : 0 < qa) (hqb : 0 < qb)
    (horder : qb ≤ qa) (hqa1 : qa ≤ 1) :
    retention n L qb < frontier (retention n L qa) := by
  rw [frontier_retention n L qa hn hL hqa]
  unfold retention
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hN : 0 < n + L * qa := by positivity
  have hmono : n + L * qb ≤ n + L * qa := by nlinarith
  have hprod : (n + L * qb) * (1 + qa) ≤ (n + L * qa) * (1 + qa) :=
    mul_le_mul_of_nonneg_right hmono (by positivity)
  have hprod2 : (n + L * qa) * (1 + qa) ≤ 2 * (n + L * qa) := by nlinarith
  have hstrict : 2 * (n + L * qa) < 2 * (n + L * qa) * (1 + qb) := by
    nlinarith [mul_pos hN hqb]
  nlinarith

#print axioms arbitrarily_close_exact_parameters
#print axioms retention_bounds
#print axioms frontier_retention
#print axioms retention_strict_frontier

end FinnishSharing

namespace FinnishSharing

abbrev Weights := Fin 8 → ℝ≥0

noncomputable def factors (w : Weights) (i : Fin 8) : ℝ := Real.exp (-(w i : ℝ))
noncomputable def reducedN (t : Fin 8 → ℝ) := t 4 * t 5 * t 6 ^ 4 / t 7 + t 0 * t 1
noncomputable def reducedL (t : Fin 8 → ℝ) := t 0 * t 1 * t 3 * (1 + t 7)
noncomputable def reducedQE (t : Fin 8 → ℝ) := t 5 * t 6
noncomputable def reducedQD (t : Fin 8 → ℝ) := t 0 * t 1 * t 2 * t 5 * t 6
noncomputable def retainE (w : Weights) := retention (reducedN (factors w))
  (reducedL (factors w)) (reducedQE (factors w))
noncomputable def retainD (w : Weights) := retention (reducedN (factors w))
  (reducedL (factors w)) (reducedQD (factors w))

theorem factors_admissible (w : Weights) (i : Fin 8) :
    0 < factors w i ∧ factors w i ≤ 1 := by
  exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (w i).coe_nonneg)⟩

theorem reduced_conditions (t : Fin 8 → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1) :
    0 < reducedN t ∧ 0 < reducedL t ∧ 0 < reducedQE t ∧ 0 < reducedQD t ∧
      reducedQD t ≤ reducedQE t ∧ reducedQE t ≤ 1 := by
  have hx0 := ht 0
  have hx1 := ht 1
  have hz := ht 2
  have hd := ht 3
  have he := ht 4
  have hf := ht 5
  have hg := ht 6
  have hh := ht 7
  have hx0p := hx0.1
  have hx1p := hx1.1
  have hzp := hz.1
  have hdp := hd.1
  have hep := he.1
  have hfp := hf.1
  have hgp := hg.1
  have hhp := hh.1
  have hx : t 0 * t 1 ≤ 1 := mul_le_one₀ hx0.2 hx1.1.le hx1.2
  have hxz : t 0 * t 1 * t 2 ≤ 1 := mul_le_one₀ hx hz.1.le hz.2
  unfold reducedN reducedL reducedQE reducedQD
  refine ⟨by positivity, by positivity, by positivity, by positivity, ?_, ?_⟩
  · have hp : 0 < t 5 * t 6 := mul_pos hf.1 hg.1
    nlinarith [mul_nonneg (sub_nonneg.mpr hxz) hp.le]
  · exact mul_le_one₀ hf.2 hg.1.le hg.2

theorem retain_bounds (w : Weights) :
    0 < retainE w ∧ retainE w < 1 ∧ 0 < retainD w ∧ retainD w < 1 ∧
      retainD w < frontier (retainE w) := by
  obtain ⟨hn,hL,hqe,hqd,ho,hq1⟩ := reduced_conditions (factors w) (factors_admissible w)
  have he := retention_bounds _ _ _ hn hL hqe
  have hd := retention_bounds _ _ _ hn hL hqd
  exact ⟨he.1,he.2,hd.1,hd.2,retention_strict_frontier _ _ _ _ hn hL hqe hqd ho hq1⟩

theorem retainE_measurable : Measurable retainE := by
  unfold retainE retention reducedN reducedL reducedQE factors
  fun_prop

theorem retainD_measurable : Measurable retainD := by
  unfold retainD retention reducedN reducedL reducedQD factors
  fun_prop

noncomputable def weightsOfFactors (t : Fin 8 → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1) : Weights :=
  fun i => ⟨-Real.log (t i), neg_nonneg.mpr (Real.log_nonpos (ht i).1.le (ht i).2)⟩

theorem factors_weightsOfFactors (t : Fin 8 → ℝ) (ht : ∀ i, 0 < t i ∧ t i ≤ 1) :
    factors (weightsOfFactors t ht) = t := by
  funext i
  change Real.exp (-(-Real.log (t i))) = t i
  rw [neg_neg, Real.exp_log (ht i).1]

#print axioms factors_admissible
#print axioms reduced_conditions
#print axioms retain_bounds
#print axioms retainE_measurable
#print axioms retainD_measurable
#print axioms factors_weightsOfFactors

end FinnishSharing

namespace FinnishSharing

noncomputable def commonFactors (A h e : ℝ) (i : Fin 8) : ℝ :=
  if i.val = 0 then e else if i.val = 4 then A * h else if i.val = 7 then h else 1
noncomputable def minusFactors (e : ℝ) (i : Fin 8) : ℝ :=
  if i.val = 0 ∨ i.val = 4 then e else 1
noncomputable def plusFactors (e : ℝ) (i : Fin 8) : ℝ := if i.val = 7 then e else 1

theorem commonFactors_admissible (A h e : ℝ) (hA : 0 < A) (hh : 0 < h)
    (hh1 : h < 1) (he : 0 < e) (he1 : e < 1) (hAh : A * h < 1) :
    ∀ i, 0 < commonFactors A h e i ∧ commonFactors A h e i ≤ 1 := by
  intro i
  fin_cases i <;> simp [commonFactors, he, he1.le, hh, hh1.le, mul_pos hA hh, hAh.le]

theorem minusFactors_admissible (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∀ i, 0 < minusFactors e i ∧ minusFactors e i ≤ 1 := by
  intro i
  fin_cases i <;> simp [minusFactors, he, he1.le]

theorem plusFactors_admissible (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∀ i, 0 < plusFactors e i ∧ plusFactors e i ≤ 1 := by
  intro i
  fin_cases i <;> simp [plusFactors, he, he1.le]

theorem common_weights_responses (A h e : ℝ) (hA : 0 < A) (hh : 0 < h)
    (hh1 : h < 1) (he : 0 < e) (he1 : e < 1) (hAh : A * h < 1) :
    let w := weightsOfFactors (commonFactors A h e)
      (commonFactors_admissible A h e hA hh hh1 he he1 hAh)
    retainE w = responseR A h e ∧ retainD w = responseS A h e := by
  dsimp only
  unfold retainE retainD
  rw [factors_weightsOfFactors]
  norm_num [retention, reducedN, reducedL, reducedQE, reducedQD, commonFactors, responseR, responseS]
  (try constructor) <;> field_simp <;> ring

theorem minus_weights_responses (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    let w := weightsOfFactors (minusFactors e) (minusFactors_admissible e he he1)
    retainE w = low e ∧ retainD w = low e := by
  dsimp only
  unfold retainE retainD
  rw [factors_weightsOfFactors]
  norm_num [retention, reducedN, reducedL, reducedQE, reducedQD, minusFactors, low]
  (try constructor) <;> field_simp <;> ring

theorem plus_weights_responses (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    let w := weightsOfFactors (plusFactors e) (plusFactors_admissible e he he1)
    retainE w = high e ∧ retainD w = high e := by
  dsimp only
  unfold retainE retainD
  rw [factors_weightsOfFactors]
  norm_num [retention, reducedN, reducedL, reducedQE, reducedQD, plusFactors, high]
  (try constructor) <;> field_simp <;> ring

#print axioms commonFactors_admissible
#print axioms minusFactors_admissible
#print axioms plusFactors_admissible
#print axioms common_weights_responses
#print axioms minus_weights_responses
#print axioms plus_weights_responses

end FinnishSharing

namespace FinnishSharing

open MeasureTheory Set

noncomputable def blend {X : Type*} [MeasurableSpace X] (c : ℝ) (w v : X) : Measure X :=
  ENNReal.ofReal c • Measure.dirac w + ENNReal.ofReal (1 - c) • Measure.dirac v

theorem blend_probability {X : Type*} [MeasurableSpace X] (c : ℝ) (w v : X)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : IsProbabilityMeasure (blend c w v) := by
  constructor
  simp only [blend, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem,
    mem_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hc0 (sub_nonneg.mpr hc1)]
  norm_num

theorem integral_blend {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (c : ℝ) (w v : X) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (f : X → ℝ) :
    (∫ x, f x ∂blend c w v) = c * f w + (1 - c) * f v := by
  have hw : Integrable f (ENNReal.ofReal c • Measure.dirac w) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hv : Integrable f (ENNReal.ofReal (1 - c) • Measure.dirac v) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [blend, integral_add_measure hw hv]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc1), smul_eq_mul]

theorem variation_blends_le {X : Type*} [MeasurableSpace X] (c : ℝ) (w v z : X)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    variation (blend c w v) (blend c w z) ≤ 1 - c := by
  let μ := blend c w v
  let ν := blend c w z
  letI : IsProbabilityMeasure μ := blend_probability c w v hc0 hc1
  letI : IsProbabilityMeasure ν := blend_probability c w z hc0 hc1
  letI : IsFiniteMeasure (μ ⊓ ν) := isFiniteMeasure_of_le μ inf_le_left
  have hm : ENNReal.ofReal c • Measure.dirac w ≤ μ := Measure.le_add_right le_rfl
  have hn : ENNReal.ofReal c • Measure.dirac w ≤ ν := Measure.le_add_right le_rfl
  have hc : ENNReal.ofReal c • Measure.dirac w ≤ μ ⊓ ν := le_inf hm hn
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ ⊓ ν) univ) (hc univ)
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem, mem_univ,
    smul_eq_mul, mul_one, ENNReal.toReal_ofReal hc0] at hreal
  change variation μ ν ≤ 1 - c
  unfold variation
  change 1 - ((μ ⊓ ν) univ).toReal ≤ 1 - c
  linarith

theorem weights_universal_strict_bound (μ ν : Measure Weights)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (hmr : ∫ w, retainE w ∂μ = a) (hms : ∫ w, retainD w ∂ν = b) :
    1 - ceiling a b < variation μ ν := by
  exact all_probability_mixtures_strict_bound μ ν retainE retainD
    retainE_measurable retainD_measurable
    (fun w => (retain_bounds w).1.le) (fun w => (retain_bounds w).2.1.le)
    (fun w => (retain_bounds w).2.2.1.le) (fun w => (retain_bounds w).2.2.2.1.le)
    (fun w => (retain_bounds w).2.2.2.2) a b ha hb hmr hms

#print axioms blend_probability
#print axioms integral_blend
#print axioms variation_blends_le
#print axioms weights_universal_strict_bound

end FinnishSharing

namespace FinnishSharing

open MeasureTheory Set

theorem exact_weight_laws_arbitrarily_close (a b η : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : b < 1) (hab : frontier a < b) (hη : 0 < η) :
    ∃ μ ν : Measure Weights, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      (∫ w, retainE w ∂μ) = a ∧ (∫ w, retainD w ∂ν) = b ∧
      variation μ ν < 1 - ceiling a b + η := by
  obtain ⟨h,e,hh,hh1,he,he1,hc,hc1,hclose,hA,hAh,hmr,hms⟩ :=
    arbitrarily_close_exact_parameters a b η ha ha1 hb hab hη
  let c := commonWeight a b h e
  let A := amplitude a b h e
  let w := weightsOfFactors (commonFactors A h e)
    (commonFactors_admissible A h e hA hh hh1 he he1 hAh)
  let v := weightsOfFactors (minusFactors e) (minusFactors_admissible e he he1)
  let z := weightsOfFactors (plusFactors e) (plusFactors_admissible e he he1)
  have hw := common_weights_responses A h e hA hh hh1 he he1 hAh
  have hv := minus_weights_responses e he he1
  have hz := plus_weights_responses e he he1
  refine ⟨blend c w v, blend c w z, blend_probability c w v hc.le hc1.le,
    blend_probability c w z hc.le hc1.le, ?_, ?_, ?_⟩
  · rw [integral_blend c w v hc.le hc1.le retainE, hw.1, hv.1]
    exact hmr
  · rw [integral_blend c w z hc.le hc1.le retainD, hw.2, hz.2]
    exact hms
  · have ht := variation_blends_le c w v z hc.le hc1.le
    change ceiling a b - η < c at hclose
    linarith

noncomputable def weightDistances (a b : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure Weights, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∫ w, retainE w ∂μ) = a ∧ (∫ w, retainD w ∂ν) = b ∧ d = variation μ ν}

theorem sharp_infimum_weight_laws (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : b < 1) (hab : frontier a < b) :
    IsGLB (weightDistances a b) (1 - ceiling a b) ∧
      (1 - ceiling a b) ∉ weightDistances a b := by
  have hstrict : ∀ d ∈ weightDistances a b, 1 - ceiling a b < d := by
    rintro d ⟨μ,ν,hμ,hν,hmr,hms,rfl⟩
    letI := hμ
    letI := hν
    exact weights_universal_strict_bound μ ν a b ha hb hmr hms
  constructor
  · constructor
    · intro d hd
      exact (hstrict d hd).le
    · intro L hL
      by_contra hnot
      have hgap : 0 < L - (1 - ceiling a b) := sub_pos.mpr (lt_of_not_ge hnot)
      obtain ⟨μ,ν,hμ,hν,hmr,hms,hclose⟩ :=
        exact_weight_laws_arbitrarily_close a b _ ha ha1 hb hab hgap
      have hlower := hL ⟨μ,ν,hμ,hν,hmr,hms,rfl⟩
      linarith
  · intro hin
    exact (lt_irrefl _ (hstrict _ hin))

abbrev Profiles := Set.range (fun w : Weights => (retainE w, retainD w))

noncomputable def profile (w : Weights) : Profiles := ⟨(retainE w, retainD w), w, rfl⟩
noncomputable def profileR (p : Profiles) : ℝ := p.val.1
noncomputable def profileS (p : Profiles) : ℝ := p.val.2

theorem profile_bounds (p : Profiles) :
    0 < profileR p ∧ profileR p < 1 ∧ 0 < profileS p ∧ profileS p < 1 ∧
      profileS p < frontier (profileR p) := by
  obtain ⟨w, hw⟩ := p.property
  have he := retain_bounds w
  simpa only [profileR, profileS, ← hw] using he

theorem profileR_measurable : Measurable profileR := measurable_fst.comp measurable_subtype_coe
theorem profileS_measurable : Measurable profileS := measurable_snd.comp measurable_subtype_coe

theorem profiles_universal_strict_bound (μ ν : Measure Profiles)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (hmr : ∫ p, profileR p ∂μ = a) (hms : ∫ p, profileS p ∂ν = b) :
    1 - ceiling a b < variation μ ν := by
  exact all_probability_mixtures_strict_bound μ ν profileR profileS
    profileR_measurable profileS_measurable
    (fun p => (profile_bounds p).1.le) (fun p => (profile_bounds p).2.1.le)
    (fun p => (profile_bounds p).2.2.1.le) (fun p => (profile_bounds p).2.2.2.1.le)
    (fun p => (profile_bounds p).2.2.2.2) a b ha hb hmr hms

#print axioms exact_weight_laws_arbitrarily_close
#print axioms sharp_infimum_weight_laws
#print axioms profile_bounds
#print axioms profileR_measurable
#print axioms profileS_measurable
#print axioms profiles_universal_strict_bound

end FinnishSharing

namespace FinnishSharing

open MeasureTheory Set

theorem profile_measurable : Measurable profile := by
  exact (retainE_measurable.prodMk retainD_measurable).subtype_mk

theorem mapped_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → Y) (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) := by
  constructor
  rw [Measure.map_apply hf MeasurableSet.univ]
  simp

theorem variation_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : X → Y) (hf : Measurable f) : variation (μ.map f) (ν.map f) ≤ variation μ ν := by
  letI := mapped_probability μ f hf
  letI := mapped_probability ν f hf
  apply (variation_is_supremum (μ.map f) (ν.map f)).2
  rintro d ⟨S,hS,rfl⟩
  have hh := (variation_is_supremum μ ν).1 ⟨f ⁻¹' S,hf hS,rfl⟩
  simpa only [measureReal_def, Measure.map_apply hf hS] using hh

theorem profile_means (μ : Measure Weights) :
    (∫ p, profileR p ∂μ.map profile) = (∫ w, retainE w ∂μ) ∧
    (∫ p, profileS p ∂μ.map profile) = (∫ w, retainD w ∂μ) := by
  constructor
  · exact integral_map_of_stronglyMeasurable profile_measurable profileR_measurable.stronglyMeasurable
  · exact integral_map_of_stronglyMeasurable profile_measurable profileS_measurable.stronglyMeasurable

noncomputable def profileDistances (a b : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure Weights, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∫ w, retainE w ∂μ) = a ∧ (∫ w, retainD w ∂ν) = b ∧
      d = variation (μ.map profile) (ν.map profile)}

theorem profile_pushforwards_strict_bound (μ ν : Measure Weights)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (a b : ℝ) (ha : 0 < a) (hb : b < 1)
    (hmr : ∫ w, retainE w ∂μ = a) (hms : ∫ w, retainD w ∂ν = b) :
    1 - ceiling a b < variation (μ.map profile) (ν.map profile) := by
  letI := mapped_probability μ profile profile_measurable
  letI := mapped_probability ν profile profile_measurable
  exact profiles_universal_strict_bound _ _ a b ha hb
    ((profile_means μ).1.trans hmr) ((profile_means ν).2.trans hms)

theorem sharp_infimum_profile_laws (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : b < 1) (hab : frontier a < b) :
    IsGLB (profileDistances a b) (1 - ceiling a b) ∧
      (1 - ceiling a b) ∉ profileDistances a b := by
  have hstrict : ∀ d ∈ profileDistances a b, 1 - ceiling a b < d := by
    rintro d ⟨μ,ν,hμ,hν,hmr,hms,rfl⟩
    letI := hμ
    letI := hν
    exact profile_pushforwards_strict_bound μ ν a b ha hb hmr hms
  constructor
  · constructor
    · intro d hd
      exact (hstrict d hd).le
    · intro L hL
      by_contra hnot
      have hgap : 0 < L - (1 - ceiling a b) := sub_pos.mpr (lt_of_not_ge hnot)
      obtain ⟨μ,ν,hμ,hν,hmr,hms,hclose⟩ :=
        exact_weight_laws_arbitrarily_close a b _ ha ha1 hb hab hgap
      letI := hμ
      letI := hν
      have hlower := hL ⟨μ,ν,hμ,hν,hmr,hms,rfl⟩
      have hmap := variation_map_le μ ν profile profile_measurable
      linarith
  · intro hin
    exact (lt_irrefl _ (hstrict _ hin))

#print axioms profile_measurable
#print axioms mapped_probability
#print axioms variation_map_le
#print axioms profile_means
#print axioms profile_pushforwards_strict_bound
#print axioms sharp_infimum_profile_laws

end FinnishSharing

namespace FinnishSharing

noncomputable def originalENumerator (t : Fin 8 → ℝ) :=
  t 2 ^ 2 * t 4 * t 5 * t 6 ^ 6 +
  t 0 * t 1 * t 2 ^ 2 * t 3 * t 5 * t 6 ^ 3 * t 7 ^ 2 +
  t 0 * t 1 * t 2 ^ 2 * t 3 * t 5 * t 6 ^ 3 * t 7 +
  t 0 * t 1 * t 2 ^ 2 * t 6 ^ 2 * t 7

noncomputable def originalEDeletion (t : Fin 8 → ℝ) :=
  t 2 ^ 2 * t 5 * t 6 ^ 3 * t 7 + t 2 ^ 2 * t 6 ^ 2 * t 7

noncomputable def originalDNumerator (t : Fin 8 → ℝ) :=
  t 1 * t 3 ^ 2 * t 4 * t 5 * t 6 ^ 6 +
  t 0 ^ 2 * t 1 ^ 3 * t 2 * t 3 ^ 3 * t 5 * t 6 ^ 3 * t 7 ^ 2 +
  t 0 ^ 2 * t 1 ^ 3 * t 2 * t 3 ^ 3 * t 5 * t 6 ^ 3 * t 7 +
  t 0 * t 1 ^ 2 * t 3 ^ 2 * t 6 ^ 2 * t 7

noncomputable def originalDDeletion (t : Fin 8 → ℝ) :=
  t 0 * t 1 ^ 2 * t 2 * t 3 ^ 2 * t 5 * t 6 ^ 3 * t 7 +
  t 1 * t 3 ^ 2 * t 6 ^ 2 * t 7

theorem six_original_masses_E (t : Fin 8 → ℝ) (hh : t 7 ≠ 0) :
    originalENumerator t = t 2 ^ 2 * t 6 ^ 2 * t 7 *
      (reducedN t + reducedL t * reducedQE t) ∧
    originalEDeletion t = t 2 ^ 2 * t 6 ^ 2 * t 7 * (1 + reducedQE t) := by
  unfold originalENumerator originalEDeletion reducedN reducedL reducedQE
  constructor <;> field_simp <;> ring

theorem six_original_masses_D (t : Fin 8 → ℝ) (hh : t 7 ≠ 0) :
    originalDNumerator t = t 1 * t 3 ^ 2 * t 6 ^ 2 * t 7 *
      (reducedN t + reducedL t * reducedQD t) ∧
    originalDDeletion t = t 1 * t 3 ^ 2 * t 6 ^ 2 * t 7 * (1 + reducedQD t) := by
  unfold originalDNumerator originalDDeletion reducedN reducedL reducedQD
  constructor <;> field_simp <;> ring

theorem normalized_six_masses (B n L q : ℝ) (hB : B ≠ 0) :
    (B * (n + L * q)) / (B * (n + L * q) + B * (1 + q)) = retention n L q := by
  rw [← mul_add, mul_div_mul_left _ _ hB]
  unfold retention
  congr 1
  ring

noncomputable def originalRetainE (w : Weights) : ℝ :=
  originalENumerator (factors w) /
    (originalENumerator (factors w) + originalEDeletion (factors w))
noncomputable def originalRetainD (w : Weights) : ℝ :=
  originalDNumerator (factors w) /
    (originalDNumerator (factors w) + originalDDeletion (factors w))

theorem original_tableau_reduction (w : Weights) :
    originalRetainE w = retainE w ∧ originalRetainD w = retainD w := by
  have ht2 := (factors_admissible w 1).1
  have ht3 := (factors_admissible w 2).1
  have ht4 := (factors_admissible w 3).1
  have ht7 := (factors_admissible w 6).1
  have ht8 := (factors_admissible w 7).1
  have he := six_original_masses_E (factors w) (ne_of_gt ht8)
  have hd := six_original_masses_D (factors w) (ne_of_gt ht8)
  constructor
  · unfold originalRetainE
    rw [he.1, he.2]
    exact normalized_six_masses _ _ _ _ (ne_of_gt (by positivity))
  · unfold originalRetainD
    rw [hd.1, hd.2]
    exact normalized_six_masses _ _ _ _ (ne_of_gt (by positivity))

open MeasureTheory Set

noncomputable def originalWeightDistances (a b : ℝ) : Set ℝ :=
  {d | ∃ μ ν : Measure Weights, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    (∫ w, originalRetainE w ∂μ) = a ∧ (∫ w, originalRetainD w ∂ν) = b ∧ d = variation μ ν}

theorem original_observables : originalRetainE = retainE ∧ originalRetainD = retainD := by
  constructor <;> funext w
  · exact (original_tableau_reduction w).1
  · exact (original_tableau_reduction w).2

theorem original_tableau_sharp_infimum (a b : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hb : b < 1) (hab : frontier a < b) :
    IsGLB (originalWeightDistances a b) (1 - ceiling a b) ∧
      (1 - ceiling a b) ∉ originalWeightDistances a b := by
  simpa only [originalWeightDistances, weightDistances, original_observables.1, original_observables.2]
    using sharp_infimum_weight_laws a b ha ha1 hb hab

#print axioms six_original_masses_E
#print axioms six_original_masses_D
#print axioms normalized_six_masses
#print axioms original_tableau_reduction
#print axioms original_observables
#print axioms original_tableau_sharp_infimum

end FinnishSharing
