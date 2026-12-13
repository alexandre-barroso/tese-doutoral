import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory

namespace MSRInformacaoBinaria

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

theorem information_le_variation {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (η : A → ℝ)
    (hη : ∀ᵐ x ∂μ, 0 ≤ η x ∧ η x ≤ 1)
    (hI : Integrable (fun x => 1-Real.binEntropy (η x)/Real.log 2) μ)
    (hV : Integrable (fun x => |2*η x-1|) μ) :
    (∫ x, 1-Real.binEntropy (η x)/Real.log 2 ∂μ) ≤ ∫ x, |2*η x-1| ∂μ := by
  apply integral_mono_ae hI hV
  filter_upwards [hη] with x hx
  exact binary_information_pointwise _ hx.1 hx.2

#print axioms entropy_lower_half
#print axioms entropy_chord
#print axioms binary_information_pointwise
#print axioms information_le_variation

end MSRInformacaoBinaria
