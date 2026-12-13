import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Lean.Elab.Tactic.Omega

open MeasureTheory Set

namespace MSROrdemKernel

noncomputable def drop (a b y : ℝ) := (max (b-y) 0)^2-(max (a-y) 0)^2

theorem drop_left {a b y : ℝ} (hab : a ≤ b) (hy : y ≤ a) :
    drop a b y = b^2-a^2-2*(b-a)*y := by
  unfold drop
  rw [max_eq_left (by linarith),max_eq_left (by linarith)]
  ring

theorem drop_middle {a b y : ℝ} (hay : a ≤ y) (hyb : y ≤ b) :
    drop a b y = (b-y)^2 := by
  unfold drop
  rw [max_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem drop_right {a b y : ℝ} (hab : a ≤ b) (hy : b ≤ y) :
    drop a b y = 0 := by
  unfold drop
  rw [max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

theorem drop_strict {a b s t : ℝ} (hab : a < b) (hst : s < t) (hsb : s < b) :
    drop a b t < drop a b s := by
  by_cases hta : t ≤ a
  · rw [drop_left hab.le hta,drop_left hab.le (le_trans hst.le hta)]
    have h := mul_pos (sub_pos.mpr hab) (sub_pos.mpr hst)
    nlinarith
  · have hat : a < t := lt_of_not_ge hta
    by_cases hsa : s ≤ a
    · rw [drop_left hab.le hsa]
      have hbase := mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hsa)
      by_cases htb : t ≤ b
      · rw [drop_middle hat.le htb]
        have hh := mul_pos (sub_pos.mpr hat) (show 0 < 2*b-a-t by linarith)
        nlinarith
      · rw [drop_right hab.le (le_of_lt (lt_of_not_ge htb))]
        have hh := sq_pos_of_pos (sub_pos.mpr hab)
        nlinarith
    · have has : a < s := lt_of_not_ge hsa
      rw [drop_middle has.le hsb.le]
      by_cases htb : t ≤ b
      · rw [drop_middle hat.le htb]
        have hh := mul_pos (sub_pos.mpr hst) (show 0 < 2*b-s-t by linarith)
        nlinarith
      · rw [drop_right hab.le (le_of_lt (lt_of_not_ge htb))]
        exact sq_pos_of_pos (sub_pos.mpr hsb)

theorem drop_antitone {a b : ℝ} (hab : a < b) : Antitone (drop a b) := by
  intro s t hst
  by_cases he : s = t
  · subst t
    exact le_rfl
  · by_cases hsb : s < b
    · exact (drop_strict hab (lt_of_le_of_ne hst he) hsb).le
    · have hbs : b ≤ s := le_of_not_gt hsb
      rw [drop_right hab.le hbs,drop_right hab.le (hbs.trans hst)]

theorem drop_bounds {a b y : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    0 ≤ drop a b y ∧ drop a b y ≤ b^2-a^2 ∧ b^2-a^2 ≤ 1 := by
  have hlo := drop_antitone hab hy.2
  rw [drop_right hab.le hb] at hlo
  have hhi := drop_antitone hab hy.1
  rw [drop_left hab.le ha] at hhi
  simp only [mul_zero,sub_zero] at hhi
  refine ⟨hlo,hhi,?_⟩
  have hbp : 0 ≤ b := ha.trans hab.le
  nlinarith [sq_nonneg a,mul_nonneg hbp (sub_nonneg.mpr hb)]

noncomputable def kernel (β x y : ℝ) := Real.exp (-β*(5*(max (x-y) 0)^2+y))

theorem kernel_pos (β x y : ℝ) : 0 < kernel β x y := Real.exp_pos _

theorem kernel_strict_ratio {β a b s t : ℝ} (hβ : 0 < β)
    (hab : a < b) (hst : s < t) (hsb : s < b) :
    kernel β b s * kernel β a t < kernel β b t * kernel β a s := by
  have hd := drop_strict hab hst hsb
  have hp : 0 < 5*β*(drop a b s-drop a b t) :=
    mul_pos (by positivity) (sub_pos.mpr hd)
  have he : (-β*(5*(max (b-t) 0)^2+t)-β*(5*(max (a-s) 0)^2+s)) -
      (-β*(5*(max (b-s) 0)^2+s)-β*(5*(max (a-t) 0)^2+t)) =
      5*β*(drop a b s-drop a b t) := by
    unfold drop
    ring
  unfold kernel
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  linarith

#print axioms drop_left
#print axioms drop_middle
#print axioms drop_right
#print axioms drop_strict
#print axioms drop_antitone
#print axioms drop_bounds
#print axioms kernel_pos
#print axioms kernel_strict_ratio

noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

theorem unit_mass : unitMeasure univ = 1 := by
  simp [unitMeasure,Real.volume_Icc]

instance : IsFiniteMeasure unitMeasure := ⟨by rw [unit_mass]; exact ENNReal.one_lt_top⟩

theorem unit_open_interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    unitMeasure (Ioo a b) = ENNReal.ofReal (b-a) := by
  unfold unitMeasure
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr]
  · exact Real.volume_Ioo
  · intro x hx
    exact ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩

theorem integral_positive_rectangle (f : ℝ × ℝ → ℝ)
    (hfi : Integrable f (unitMeasure.prod unitMeasure)) (hf : ∀ z, 0 ≤ f z)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hpos : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo c d, 0 < f (s,t)) :
    0 < ∫ z, f z ∂unitMeasure.prod unitMeasure := by
  apply (integral_pos_iff_support_of_nonneg hf hfi).mpr
  have hsub : Ioo a b ×ˢ Ioo c d ⊆ Function.support f := by
    intro z hz
    exact (Function.mem_support).mpr (ne_of_gt (hpos z.1 hz.1 z.2 hz.2))
  have hvol : 0 < (unitMeasure.prod unitMeasure) (Ioo a b ×ˢ Ioo c d) := by
    rw [Measure.prod_prod,unit_open_interval ha hb,unit_open_interval hc hd]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcd)))
  exact lt_of_lt_of_le hvol (measure_mono hsub)

noncomputable def cross (h wa wb : ℝ → ℝ) (z : ℝ × ℝ) :=
  (h z.2-h z.1)*(wb z.2*wa z.1-wb z.1*wa z.2)

theorem cross_integrable (h wa wb : ℝ → ℝ)
    (ha : Integrable wa unitMeasure) (hb : Integrable wb unitMeasure)
    (hha : Integrable (fun x => h x*wa x) unitMeasure)
    (hhb : Integrable (fun x => h x*wb x) unitMeasure) :
    Integrable (cross h wa wb) (unitMeasure.prod unitMeasure) := by
  have h1 := ha.mul_prod hhb
  have h2 := hb.mul_prod hha
  have h3 := hha.mul_prod hb
  have h4 := hhb.mul_prod ha
  have hh := ((h1.sub h2).sub h3).add h4
  have he : (fun z : ℝ × ℝ =>
      wa z.1*(h z.2*wb z.2)-wb z.1*(h z.2*wa z.2)-
        (h z.1*wa z.1)*wb z.2+(h z.1*wb z.1)*wa z.2) = cross h wa wb := by
    funext z
    dsimp [cross]
    ring
  rw [← he]
  exact hh

theorem cross_integral (h wa wb : ℝ → ℝ)
    (ha : Integrable wa unitMeasure) (hb : Integrable wb unitMeasure)
    (hha : Integrable (fun x => h x*wa x) unitMeasure)
    (hhb : Integrable (fun x => h x*wb x) unitMeasure) :
    (∫ z, cross h wa wb z ∂unitMeasure.prod unitMeasure) =
      2*((∫ x,wa x ∂unitMeasure)*(∫ x,h x*wb x ∂unitMeasure)-
        (∫ x,wb x ∂unitMeasure)*(∫ x,h x*wa x ∂unitMeasure)) := by
  have hfun : cross h wa wb = fun z : ℝ × ℝ =>
      ((wa z.1*(h z.2*wb z.2)-wb z.1*(h z.2*wa z.2))-
        (h z.1*wa z.1)*wb z.2)+(h z.1*wb z.1)*wa z.2 := by
    funext z
    dsimp [cross]
    ring
  rw [hfun]
  have h1 := ha.mul_prod hhb
  have h2 := hb.mul_prod hha
  have h3 := hha.mul_prod hb
  have h4 := hhb.mul_prod ha
  have he1 := integral_add ((h1.sub h2).sub h3) h4
  have he2 := integral_sub (h1.sub h2) h3
  have he3 := integral_sub h1 h2
  simp only [Pi.sub_apply] at he1 he2 he3
  rw [he1,he2,he3]
  rw [integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) wa (fun x => h x*wb x),
    integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) wb (fun x => h x*wa x),
    integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) (fun x => h x*wa x) wb,
    integral_prod_mul (μ := unitMeasure) (ν := unitMeasure) (fun x => h x*wb x) wa]
  ring

theorem normalized_strict_of_rectangle (h wa wb : ℝ → ℝ)
    (ha : Integrable wa unitMeasure) (hb : Integrable wb unitMeasure)
    (hha : Integrable (fun x => h x*wa x) unitMeasure)
    (hhb : Integrable (fun x => h x*wb x) unitMeasure)
    (hza : 0 < ∫ x,wa x ∂unitMeasure) (hzb : 0 < ∫ x,wb x ∂unitMeasure)
    (hnonneg : ∀ z, 0 ≤ cross h wa wb z)
    (a b c d : ℝ) (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hcd : c < d) (hd1 : d ≤ 1)
    (hpos : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo c d, 0 < cross h wa wb (s,t)) :
    (∫ x,h x*wa x ∂unitMeasure)/(∫ x,wa x ∂unitMeasure) <
      (∫ x,h x*wb x ∂unitMeasure)/(∫ x,wb x ∂unitMeasure) := by
  have hp := integral_positive_rectangle (cross h wa wb)
    (cross_integrable h wa wb ha hb hha hhb) hnonneg a b c d ha0 hab hb1 hc0 hcd hd1 hpos
  rw [cross_integral h wa wb ha hb hha hhb] at hp
  apply (div_lt_div_iff₀ hza hzb).mpr
  nlinarith

#print axioms unit_mass
#print axioms unit_open_interval
#print axioms integral_positive_rectangle
#print axioms cross_integrable
#print axioms cross_integral
#print axioms normalized_strict_of_rectangle

theorem kernel_ratio_le {β a b s t : ℝ} (hβ : 0 < β)
    (hab : a < b) (hst : s ≤ t) :
    kernel β b s*kernel β a t ≤ kernel β b t*kernel β a s := by
  have hd := drop_antitone hab hst
  have hp : 0 ≤ 5*β*(drop a b s-drop a b t) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hd)
  have he : (-β*(5*(max (b-t) 0)^2+t)-β*(5*(max (a-s) 0)^2+s)) -
      (-β*(5*(max (b-s) 0)^2+s)-β*(5*(max (a-t) 0)^2+t)) =
      5*β*(drop a b s-drop a b t) := by
    unfold drop
    ring
  unfold kernel
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem kernel_antitone (β y : ℝ) (hβ : 0 ≤ β) : Antitone (fun x => kernel β x y) := by
  intro a b hab
  have hm : max (a-y) 0 ≤ max (b-y) 0 := max_le_max_right 0 (by linarith)
  have hp := mul_nonneg (sub_nonneg.mpr hm)
    (show 0 ≤ max (b-y) 0+max (a-y) 0 by positivity)
  have hs : (max (a-y) 0)^2 ≤ (max (b-y) 0)^2 := by nlinarith
  have hh := mul_nonneg hβ (sub_nonneg.mpr hs)
  unfold kernel
  apply Real.exp_le_exp.mpr
  nlinarith

theorem kernel_continuous (β x : ℝ) : Continuous (fun y => kernel β x y) := by
  unfold kernel
  fun_prop

noncomputable def rowWeight (β : ℝ) (R : ℝ → ℝ) (x y : ℝ) := R y*kernel β x y

theorem row_integrable (β x : ℝ) (R : ℝ → ℝ)
    (hR : Antitone R) (hpos : ∀ y, 0 < R y) :
    Integrable (rowWeight β R x) unitMeasure := by
  have hk : Integrable (fun y => kernel β x y) unitMeasure :=
    (kernel_continuous β x).continuousOn.integrableOn_Icc
  have hbound : ∀ᵐ y ∂unitMeasure, ‖R y‖ ≤ R 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (hpos y)]
    exact hR hy.1
  exact hk.bdd_mul hR.measurable.aestronglyMeasurable hbound

theorem row_mass_pos (β x : ℝ) (R : ℝ → ℝ)
    (hR : Antitone R) (hpos : ∀ y, 0 < R y) :
    0 < ∫ y,rowWeight β R x y ∂unitMeasure := by
  have hp : ∀ y,0 < rowWeight β R x y := fun y => mul_pos (hpos y) (kernel_pos β x y)
  have hs : Function.support (rowWeight β R x) = univ := by
    ext y
    simp only [Function.mem_support,mem_univ,iff_true]
    exact ne_of_gt (hp y)
  apply (integral_pos_iff_support_of_nonneg (fun y => (hp y).le)
    (row_integrable β x R hR hpos)).mpr
  rw [hs,unit_mass]
  exact zero_lt_one

theorem monotone_weighted_integrable (H : ℝ → ℝ) (hH : Monotone H)
    (w : ℝ → ℝ) (hw : Integrable w unitMeasure) :
    Integrable (fun y => H y*w y) unitMeasure := by
  apply hw.bdd_mul (c := |H 0|+|H 1|) hH.measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  have hlo := hH hy.1
  have hhi := hH hy.2
  constructor
  · linarith [neg_abs_le (H 0),abs_nonneg (H 1)]
  · linarith [le_abs_self (H 1),abs_nonneg (H 0)]

noncomputable def future (β : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => fun x => ∫ y,rowWeight β (future β n) x y ∂unitMeasure

theorem future_positive_antitone (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    (∀ x,0 < future β n x) ∧ Antitone (future β n) := by
  induction n with
  | zero =>
    constructor
    · intro x
      exact zero_lt_one
    · intro a b hab
      exact le_rfl
  | succ n ih =>
    constructor
    · intro x
      exact row_mass_pos β x (future β n) ih.2 ih.1
    · intro a b hab
      apply integral_mono (row_integrable β b (future β n) ih.2 ih.1)
        (row_integrable β a (future β n) ih.2 ih.1)
      intro y
      exact mul_le_mul_of_nonneg_left (kernel_antitone β y hβ hab) (ih.1 y).le

theorem row_cross_le (β a b : ℝ) (hβ : 0 < β) (hab : a < b)
    (R : ℝ → ℝ) (hRpos : ∀ y,0 < R y) {s t : ℝ} (hst : s ≤ t) :
    rowWeight β R b s*rowWeight β R a t ≤ rowWeight β R b t*rowWeight β R a s := by
  have hh := mul_le_mul_of_nonneg_right (kernel_ratio_le hβ hab hst)
    (mul_nonneg (hRpos s).le (hRpos t).le)
  calc
    _ = (kernel β b s*kernel β a t)*(R s*R t) := by dsimp [rowWeight]; ring
    _ ≤ (kernel β b t*kernel β a s)*(R s*R t) := hh
    _ = _ := by dsimp [rowWeight]; ring

theorem row_cross_lt (β a b : ℝ) (hβ : 0 < β) (hab : a < b)
    (R : ℝ → ℝ) (hRpos : ∀ y,0 < R y) {s t : ℝ} (hst : s < t) (hsb : s < b) :
    rowWeight β R b s*rowWeight β R a t < rowWeight β R b t*rowWeight β R a s := by
  have hh := mul_lt_mul_of_pos_right (kernel_strict_ratio hβ hab hst hsb)
    (mul_pos (hRpos s) (hRpos t))
  calc
    _ = (kernel β b s*kernel β a t)*(R s*R t) := by dsimp [rowWeight]; ring
    _ < (kernel β b t*kernel β a s)*(R s*R t) := hh
    _ = _ := by dsimp [rowWeight]; ring

theorem cross_nonneg_of_monotone (H wa wb : ℝ → ℝ) (hH : Monotone H)
    (hratio : ∀ s t,s ≤ t → wb s*wa t ≤ wb t*wa s) :
    ∀ z,0 ≤ cross H wa wb z := by
  intro ⟨s,t⟩
  by_cases hst : s ≤ t
  · exact mul_nonneg (sub_nonneg.mpr (hH hst)) (sub_nonneg.mpr (hratio s t hst))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (hH (le_of_not_ge hst)))
      (sub_nonpos.mpr (hratio t s (le_of_not_ge hst)))

#print axioms kernel_ratio_le
#print axioms kernel_antitone
#print axioms kernel_continuous
#print axioms row_integrable
#print axioms row_mass_pos
#print axioms monotone_weighted_integrable
#print axioms future_positive_antitone
#print axioms row_cross_le
#print axioms row_cross_lt
#print axioms cross_nonneg_of_monotone

noncomputable def operator (β : ℝ) (R H : ℝ → ℝ) (x : ℝ) :=
  (∫ y,H y*rowWeight β R x y ∂unitMeasure)/(∫ y,rowWeight β R x y ∂unitMeasure)

theorem operator_monotone (β : ℝ) (hβ : 0 < β) (R H : ℝ → ℝ)
    (hR : Antitone R) (hRpos : ∀ y,0 < R y) (hH : Monotone H) :
    Monotone (operator β R H) := by
  intro a b hab
  by_cases he : a = b
  · subst b
    exact le_rfl
  have hlt : a < b := lt_of_le_of_ne hab he
  have ha := row_integrable β a R hR hRpos
  have hb := row_integrable β b R hR hRpos
  have hha := monotone_weighted_integrable H hH _ ha
  have hhb := monotone_weighted_integrable H hH _ hb
  have hnn := cross_nonneg_of_monotone H _ _ hH
    (fun s t hst => row_cross_le β a b hβ hlt R hRpos hst)
  have hi : 0 ≤ ∫ z,cross H (rowWeight β R a) (rowWeight β R b) z
      ∂unitMeasure.prod unitMeasure := integral_nonneg hnn
  rw [cross_integral H _ _ ha hb hha hhb] at hi
  unfold operator
  apply (div_le_div_iff₀ (row_mass_pos β a R hR hRpos)
    (row_mass_pos β b R hR hRpos)).mpr
  nlinarith

theorem operator_strict_rectangle (β a b : ℝ) (hβ : 0 < β) (hab : a < b)
    (R H : ℝ → ℝ) (hR : Antitone R) (hRpos : ∀ y,0 < R y) (hH : Monotone H)
    (c d e f : ℝ) (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (he : 0 ≤ e) (hef : e < f) (hf : f ≤ 1) (hsep : d ≤ e) (hdb : d ≤ b)
    (hgap : ∀ s ∈ Ioo c d,∀ t ∈ Ioo e f,H s < H t) :
    operator β R H a < operator β R H b := by
  have ha := row_integrable β a R hR hRpos
  have hb := row_integrable β b R hR hRpos
  apply normalized_strict_of_rectangle H _ _ ha hb
    (monotone_weighted_integrable H hH _ ha)
    (monotone_weighted_integrable H hH _ hb)
    (row_mass_pos β a R hR hRpos) (row_mass_pos β b R hR hRpos)
    (cross_nonneg_of_monotone H _ _ hH
      (fun s t hst => row_cross_le β a b hβ hab R hRpos hst))
    c d e f hc hcd hd he hef hf
  intro s hs t ht
  apply mul_pos (sub_pos.mpr (hgap s hs t ht))
  apply sub_pos.mpr
  apply row_cross_lt β a b hβ hab R hRpos
  · exact lt_trans (lt_of_lt_of_le hs.2 hsep) ht.1
  · exact lt_of_lt_of_le hs.2 hdb

theorem operator_strict (β : ℝ) (hβ : 0 < β) (R H : ℝ → ℝ)
    (hR : Antitone R) (hRpos : ∀ y,0 < R y) (hH : Monotone H)
    (hHs : StrictMonoOn H (Icc 0 1)) : StrictMonoOn (operator β R H) (Icc 0 1) := by
  intro a ha b hb hab
  have hbp : 0 < b := lt_of_le_of_lt ha.1 hab
  have hb1 : b ≤ 1 := hb.2
  apply operator_strict_rectangle β a b hβ hab R H hR hRpos hH
    0 (b/2) (1/2) 1 (by norm_num) (by linarith) (by linarith)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  intro s hs t ht
  apply hHs ⟨hs.1.le,by linarith [hs.2]⟩ ⟨by linarith [ht.1],ht.2.le⟩
  linarith [hs.2,ht.1]

noncomputable def threshold (θ y : ℝ) : ℝ := if θ ≤ y then 1 else 0

theorem threshold_monotone (θ : ℝ) : Monotone (threshold θ) := by
  intro a b hab
  by_cases ha : θ ≤ a
  · simp [threshold,ha,ha.trans hab]
  · by_cases hb : θ ≤ b <;> simp [threshold,ha,hb]

theorem operator_threshold_strict (β θ : ℝ) (hβ : 0 < β) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (R : ℝ → ℝ) (hR : Antitone R) (hRpos : ∀ y,0 < R y) :
    StrictMonoOn (operator β R (threshold θ)) (Icc 0 1) := by
  intro a ha b hb hab
  have hbp : 0 < b := lt_of_le_of_lt ha.1 hab
  apply operator_strict_rectangle β a b hβ hab R (threshold θ) hR hRpos
    (threshold_monotone θ) 0 (min θ b) θ 1 (by norm_num)
    (lt_min hθ.1 hbp) ((min_le_right θ b).trans hb.2)
    hθ.1.le hθ.2 (by norm_num) (min_le_left θ b) (min_le_right θ b)
  intro s hs t ht
  have hstheta : s < θ := lt_of_lt_of_le hs.2 (min_le_left θ b)
  simp [threshold,not_le.mpr hstheta,ht.1.le]

noncomputable def transition (β : ℝ) (n : ℕ) (x y : ℝ) :=
  rowWeight β (future β n) x y/future β (n+1) x

theorem transition_positive (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (x y : ℝ) :
    0 < transition β n x y := by
  exact div_pos (mul_pos ((future_positive_antitone β hβ n).1 y) (kernel_pos β x y))
    ((future_positive_antitone β hβ (n+1)).1 x)

theorem transition_normalized (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (x : ℝ) :
    (∫ y,transition β n x y ∂unitMeasure) = 1 := by
  simp only [transition,div_eq_mul_inv,integral_mul_const]
  exact mul_inv_cancel₀ (ne_of_gt ((future_positive_antitone β hβ (n+1)).1 x))

noncomputable def response (β : ℝ) (tail : ℕ) (θ : ℝ) : ℕ → ℝ → ℝ
  | 0 => threshold θ
  | n+1 => operator β (future β (tail+n)) (response β tail θ n)

theorem response_monotone (β : ℝ) (hβ : 0 < β) (tail : ℕ) (θ : ℝ) (n : ℕ) :
    Monotone (response β tail θ n) := by
  induction n with
  | zero => exact threshold_monotone θ
  | succ n ih =>
    exact operator_monotone β hβ _ _ (future_positive_antitone β hβ.le (tail+n)).2
      (future_positive_antitone β hβ.le (tail+n)).1 ih

theorem response_strict (β : ℝ) (hβ : 0 < β) (tail : ℕ) (θ : ℝ)
    (hθ : θ ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    StrictMonoOn (response β tail θ (n+1)) (Icc 0 1) := by
  induction n with
  | zero =>
    exact operator_threshold_strict β θ hβ hθ _
      (future_positive_antitone β hβ.le (tail+0)).2
      (future_positive_antitone β hβ.le (tail+0)).1
  | succ n ih =>
    exact operator_strict β hβ _ _ (future_positive_antitone β hβ.le (tail+(n+1))).2
      (future_positive_antitone β hβ.le (tail+(n+1))).1
      (response_monotone β hβ tail θ (n+1)) ih

#print axioms operator_monotone
#print axioms operator_strict_rectangle
#print axioms operator_strict
#print axioms threshold_monotone
#print axioms operator_threshold_strict
#print axioms transition_positive
#print axioms transition_normalized
#print axioms response_monotone
#print axioms response_strict

theorem kernel_joint_continuous (β : ℝ) :
    Continuous (fun z : ℝ × ℝ => kernel β z.1 z.2) := by
  unfold kernel
  fun_prop

theorem future_continuous (β : ℝ) (n : ℕ) : Continuous (future β n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf : Continuous (fun z : ℝ × ℝ => rowWeight β (future β n) z.1 z.2) :=
      (ih.comp continuous_snd).mul (kernel_joint_continuous β)
    exact continuous_parametric_integral_of_continuous hf isCompact_Icc

theorem transition_joint_continuous (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => transition β n z.1 z.2) := by
  exact ((future_continuous β n).comp continuous_snd |>.mul (kernel_joint_continuous β)).div
    ((future_continuous β (n+1)).comp continuous_fst)
    (fun z => ne_of_gt ((future_positive_antitone β hβ (n+1)).1 z.1))

theorem operator_eq_transition (β : ℝ) (n : ℕ) (H : ℝ → ℝ) (x : ℝ) :
    operator β (future β n) H x = ∫ y,H y*transition β n x y ∂unitMeasure := by
  unfold operator transition
  simp_rw [div_eq_mul_inv,← mul_assoc]
  rw [integral_mul_const]
  rfl

theorem operator_bounds (β x : ℝ) (R H : ℝ → ℝ)
    (hR : Antitone R) (hRpos : ∀ y,0 < R y) (hH : Monotone H)
    (hHbounds : ∀ y,H y ∈ Icc (0:ℝ) 1) : operator β R H x ∈ Icc (0:ℝ) 1 := by
  have hw := row_integrable β x R hR hRpos
  have hHw := monotone_weighted_integrable H hH _ hw
  have hz := row_mass_pos β x R hR hRpos
  have hn : 0 ≤ ∫ y,H y*rowWeight β R x y ∂unitMeasure := by
    apply integral_nonneg
    intro y
    exact mul_nonneg (hHbounds y).1 (mul_pos (hRpos y) (kernel_pos β x y)).le
  have hupper : (∫ y,H y*rowWeight β R x y ∂unitMeasure) ≤
      ∫ y,rowWeight β R x y ∂unitMeasure := by
    apply integral_mono hHw hw
    intro y
    exact mul_le_of_le_one_left (mul_pos (hRpos y) (kernel_pos β x y)).le (hHbounds y).2
  constructor
  · exact div_nonneg hn hz.le
  · exact (div_le_one hz).mpr hupper

theorem response_bounds (β : ℝ) (hβ : 0 < β) (tail : ℕ) (θ : ℝ) (n : ℕ) :
    ∀ x,response β tail θ n x ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero =>
    intro x
    by_cases hh : θ ≤ x <;> simp [response,threshold,hh]
  | succ n ih =>
    intro x
    exact operator_bounds β x _ _ (future_positive_antitone β hβ.le (tail+n)).2
      (future_positive_antitone β hβ.le (tail+n)).1
      (response_monotone β hβ tail θ n) ih

#print axioms kernel_joint_continuous
#print axioms future_continuous
#print axioms transition_joint_continuous
#print axioms operator_eq_transition
#print axioms operator_bounds
#print axioms response_bounds

noncomputable def inputGap (u₀ u₁ t : ℝ) := |u₁-t|-|u₀-t|

theorem inputGap_left {u₀ u₁ t : ℝ} (hu : u₀ ≤ u₁) (ht : t ≤ u₀) :
    inputGap u₀ u₁ t = u₁-u₀ := by
  unfold inputGap
  rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
  ring

theorem inputGap_middle {u₀ u₁ t : ℝ} (h₀ : u₀ ≤ t) (h₁ : t ≤ u₁) :
    inputGap u₀ u₁ t = u₁+u₀-2*t := by
  unfold inputGap
  rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
  ring

theorem inputGap_right {u₀ u₁ t : ℝ} (hu : u₀ ≤ u₁) (ht : u₁ ≤ t) :
    inputGap u₀ u₁ t = u₀-u₁ := by
  unfold inputGap
  rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
  ring

theorem inputGap_strict {u₀ u₁ s t : ℝ} (hu : u₀ < u₁)
    (hst : s < t) (hs : s < u₁) (ht : u₀ < t) :
    inputGap u₀ u₁ t < inputGap u₀ u₁ s := by
  by_cases hs₀ : s ≤ u₀
  · rw [inputGap_left hu.le hs₀]
    by_cases ht₁ : t ≤ u₁
    · rw [inputGap_middle ht.le ht₁]
      linarith
    · rw [inputGap_right hu.le (le_of_not_ge ht₁)]
      linarith
  · rw [inputGap_middle (le_of_not_ge hs₀) hs.le]
    by_cases ht₁ : t ≤ u₁
    · rw [inputGap_middle ht.le ht₁]
      linarith
    · rw [inputGap_right hu.le (le_of_not_ge ht₁)]
      linarith

theorem inputGap_antitone {u₀ u₁ : ℝ} (hu : u₀ < u₁) :
    Antitone (inputGap u₀ u₁) := by
  intro s t hst
  by_cases he : s = t
  · subst t
    exact le_rfl
  · by_cases hs : s < u₁
    · by_cases ht : u₀ < t
      · exact (inputGap_strict hu (lt_of_le_of_ne hst he) hs ht).le
      · have ht₀ : t ≤ u₀ := le_of_not_gt ht
        rw [inputGap_left hu.le ht₀,inputGap_left hu.le (hst.trans ht₀)]
    · have hs₁ : u₁ ≤ s := le_of_not_gt hs
      rw [inputGap_right hu.le hs₁,inputGap_right hu.le (hs₁.trans hst)]

noncomputable def inputCost (u x : ℝ) := 30*min x (1-x)+10*|u-x|+x

noncomputable def initialFactor (β u x : ℝ) := Real.exp (-β*inputCost u x)

theorem initialFactor_pos (β u x : ℝ) : 0 < initialFactor β u x := Real.exp_pos _

theorem initialFactor_continuous (β u : ℝ) : Continuous (initialFactor β u) := by
  unfold initialFactor inputCost
  fun_prop

theorem initialFactor_cross_le {β u₀ u₁ s t : ℝ} (hβ : 0 < β)
    (hu : u₀ < u₁) (hst : s ≤ t) :
    initialFactor β u₁ s*initialFactor β u₀ t ≤
      initialFactor β u₁ t*initialFactor β u₀ s := by
  have hd := inputGap_antitone hu hst
  have hp := mul_nonneg (show 0 ≤ 10*β by positivity) (sub_nonneg.mpr hd)
  have he : (-β*inputCost u₁ t-β*inputCost u₀ s)-
      (-β*inputCost u₁ s-β*inputCost u₀ t) = 10*β*(inputGap u₀ u₁ s-inputGap u₀ u₁ t) := by
    unfold inputCost inputGap
    ring
  unfold initialFactor
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

theorem initialFactor_cross_lt {β u₀ u₁ s t : ℝ} (hβ : 0 < β)
    (hu : u₀ < u₁) (hst : s < t) (hs : s < u₁) (ht : u₀ < t) :
    initialFactor β u₁ s*initialFactor β u₀ t <
      initialFactor β u₁ t*initialFactor β u₀ s := by
  have hd := inputGap_strict hu hst hs ht
  have hp := mul_pos (show 0 < 10*β by positivity) (sub_pos.mpr hd)
  have he : (-β*inputCost u₁ t-β*inputCost u₀ s)-
      (-β*inputCost u₁ s-β*inputCost u₀ t) = 10*β*(inputGap u₀ u₁ s-inputGap u₀ u₁ t) := by
    unfold inputCost inputGap
    ring
  unfold initialFactor
  rw [← Real.exp_add,← Real.exp_add]
  apply Real.exp_lt_exp.mpr
  linarith

noncomputable def sourceWeight (β : ℝ) (N : ℕ) (u x : ℝ) :=
  future β N x*initialFactor β u x

theorem source_integrable (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u : ℝ) :
    Integrable (sourceWeight β N u) unitMeasure := by
  have hR := future_positive_antitone β hβ N
  have hk : Integrable (initialFactor β u) unitMeasure :=
    (initialFactor_continuous β u).continuousOn.integrableOn_Icc
  have hbound : ∀ᵐ y ∂unitMeasure, ‖future β N y‖ ≤ future β N 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs,abs_of_pos (hR.1 y)]
    exact hR.2 hy.1
  exact hk.bdd_mul hR.2.measurable.aestronglyMeasurable hbound

theorem source_mass_pos (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u : ℝ) :
    0 < ∫ x,sourceWeight β N u x ∂unitMeasure := by
  have hp : ∀ x,0 < sourceWeight β N u x := fun x =>
    mul_pos ((future_positive_antitone β hβ N).1 x) (initialFactor_pos β u x)
  have hs : Function.support (sourceWeight β N u) = univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact ne_of_gt (hp x)
  apply (integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    (source_integrable β hβ N u)).mpr
  rw [hs,unit_mass]
  exact zero_lt_one

theorem source_cross_le {β u₀ u₁ s t : ℝ} (hβ : 0 < β) (N : ℕ)
    (hu : u₀ < u₁) (hst : s ≤ t) :
    sourceWeight β N u₁ s*sourceWeight β N u₀ t ≤
      sourceWeight β N u₁ t*sourceWeight β N u₀ s := by
  have hp := future_positive_antitone β hβ.le N
  have hh := mul_le_mul_of_nonneg_right (initialFactor_cross_le hβ hu hst)
    (mul_nonneg (hp.1 s).le (hp.1 t).le)
  calc
    _ = (initialFactor β u₁ s*initialFactor β u₀ t)*(future β N s*future β N t) := by
      dsimp [sourceWeight]; ring
    _ ≤ (initialFactor β u₁ t*initialFactor β u₀ s)*(future β N s*future β N t) := hh
    _ = _ := by dsimp [sourceWeight]; ring

theorem source_cross_lt {β u₀ u₁ s t : ℝ} (hβ : 0 < β) (N : ℕ)
    (hu : u₀ < u₁) (hst : s < t) (hs : s < u₁) (ht : u₀ < t) :
    sourceWeight β N u₁ s*sourceWeight β N u₀ t <
      sourceWeight β N u₁ t*sourceWeight β N u₀ s := by
  have hp := future_positive_antitone β hβ.le N
  have hh := mul_lt_mul_of_pos_right (initialFactor_cross_lt hβ hu hst hs ht)
    (mul_pos (hp.1 s) (hp.1 t))
  calc
    _ = (initialFactor β u₁ s*initialFactor β u₀ t)*(future β N s*future β N t) := by
      dsimp [sourceWeight]; ring
    _ < (initialFactor β u₁ t*initialFactor β u₀ s)*(future β N s*future β N t) := hh
    _ = _ := by dsimp [sourceWeight]; ring

#print axioms inputGap_left
#print axioms inputGap_middle
#print axioms inputGap_right
#print axioms inputGap_strict
#print axioms inputGap_antitone
#print axioms initialFactor_pos
#print axioms initialFactor_continuous
#print axioms initialFactor_cross_le
#print axioms initialFactor_cross_lt
#print axioms source_integrable
#print axioms source_mass_pos
#print axioms source_cross_le
#print axioms source_cross_lt

noncomputable def sourceDensity (β : ℝ) (N : ℕ) (u x : ℝ) :=
  sourceWeight β N u x/(∫ y,sourceWeight β N u y ∂unitMeasure)

theorem sourceDensity_positive (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u x : ℝ) :
    0 < sourceDensity β N u x :=
  div_pos (mul_pos ((future_positive_antitone β hβ N).1 x) (initialFactor_pos β u x))
    (source_mass_pos β hβ N u)

theorem sourceDensity_normalized (β : ℝ) (hβ : 0 ≤ β) (N : ℕ) (u : ℝ) :
    (∫ x,sourceDensity β N u x ∂unitMeasure) = 1 := by
  simp only [sourceDensity,div_eq_mul_inv,integral_mul_const]
  exact mul_inv_cancel₀ (ne_of_gt (source_mass_pos β hβ N u))

theorem sourceDensity_continuous (β : ℝ) (N : ℕ) (u : ℝ) :
    Continuous (sourceDensity β N u) :=
  ((future_continuous β N).mul (initialFactor_continuous β u)).div_const _

noncomputable def sourceExpectation (β : ℝ) (N : ℕ) (u : ℝ) (H : ℝ → ℝ) :=
  (∫ y,H y*sourceWeight β N u y ∂unitMeasure)/(∫ y,sourceWeight β N u y ∂unitMeasure)

theorem sourceExpectation_integral (β : ℝ) (N : ℕ) (u : ℝ) (H : ℝ → ℝ) :
    sourceExpectation β N u H = ∫ y,H y*sourceDensity β N u y ∂unitMeasure := by
  unfold sourceExpectation sourceDensity
  simp_rw [div_eq_mul_inv,← mul_assoc]
  rw [integral_mul_const]

theorem sourceExpectation_strict_rectangle (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (u₀ u₁ : ℝ) (hu : u₀ < u₁) (H : ℝ → ℝ) (hH : Monotone H)
    (a b c d : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1)
    (hsep : b ≤ c) (hbu : b ≤ u₁) (huc : u₀ ≤ c)
    (hgap : ∀ s ∈ Ioo a b,∀ t ∈ Ioo c d,H s < H t) :
    sourceExpectation β N u₀ H < sourceExpectation β N u₁ H := by
  have hwa := source_integrable β hβ.le N u₀
  have hwb := source_integrable β hβ.le N u₁
  apply normalized_strict_of_rectangle H _ _ hwa hwb
    (monotone_weighted_integrable H hH _ hwa)
    (monotone_weighted_integrable H hH _ hwb)
    (source_mass_pos β hβ.le N u₀) (source_mass_pos β hβ.le N u₁)
    (cross_nonneg_of_monotone H _ _ hH (fun s t hst => source_cross_le hβ N hu hst))
    a b c d ha hab hb hc hcd hd
  intro s hs t ht
  apply mul_pos (sub_pos.mpr (hgap s hs t ht))
  exact sub_pos.mpr (source_cross_lt hβ N hu
    (lt_trans (lt_of_lt_of_le hs.2 hsep) ht.1)
    (lt_of_lt_of_le hs.2 hbu) (lt_of_le_of_lt huc ht.1))

theorem sourceExpectation_strict (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Icc (0:ℝ) 1) (h₁ : u₁ ∈ Icc (0:ℝ) 1)
    (hu : u₀ < u₁) (H : ℝ → ℝ) (hH : Monotone H)
    (hHs : StrictMonoOn H (Icc 0 1)) :
    sourceExpectation β N u₀ H < sourceExpectation β N u₁ H := by
  apply sourceExpectation_strict_rectangle β hβ N u₀ u₁ hu H hH
    u₀ ((u₀+u₁)/2) ((u₀+u₁)/2) u₁ h₀.1 (by linarith)
    (by linarith [h₁.2]) (by linarith [h₀.1]) (by linarith) h₁.2
    le_rfl (by linarith) (by linarith)
  intro s hs t ht
  apply hHs ⟨by linarith [h₀.1,hs.1],by linarith [h₁.2,hs.2]⟩
    ⟨by linarith [h₀.1,ht.1],by linarith [h₁.2,ht.2]⟩
  linarith [hs.2,ht.1]

theorem sourceExpectation_threshold_strict (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Icc (0:ℝ) 1) (h₁ : u₁ ∈ Icc (0:ℝ) 1)
    (hu : u₀ < u₁) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    sourceExpectation β N u₀ (threshold θ) < sourceExpectation β N u₁ (threshold θ) := by
  have hu₁ : 0 < u₁ := lt_of_le_of_lt h₀.1 hu
  have hu₀ : u₀ < 1 := lt_of_lt_of_le hu h₁.2
  apply sourceExpectation_strict_rectangle β hβ N u₀ u₁ hu (threshold θ)
    (threshold_monotone θ) 0 (min θ u₁) (max θ u₀) 1 (by norm_num)
    (lt_min hθ.1 hu₁) ((min_le_right θ u₁).trans h₁.2)
    (le_trans hθ.1.le (le_max_left θ u₀)) (max_lt hθ.2 hu₀) (by norm_num)
    ((min_le_left θ u₁).trans (le_max_left θ u₀)) (min_le_right θ u₁) (le_max_right θ u₀)
  intro s hs t ht
  have hsθ : s < θ := lt_of_lt_of_le hs.2 (min_le_left θ u₁)
  have hθt : θ ≤ t := le_trans (le_max_left θ u₀) ht.1.le
  simp [threshold,not_le.mpr hsθ,hθt]

noncomputable def sourceProbability (β : ℝ) (N : ℕ) (u : ℝ) (i : ℕ) (θ : ℝ) :=
  sourceExpectation β N u (response β (N-i) θ i)

theorem sourceProbability_strict (β : ℝ) (hβ : 0 < β) (N i : ℕ) (hi : i ≤ N)
    (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Icc (0:ℝ) 1) (h₁ : u₁ ∈ Icc (0:ℝ) 1)
    (hu : u₀ < u₁) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    sourceProbability β N u₀ i θ < sourceProbability β N u₁ i θ := by
  cases i with
  | zero =>
    exact sourceExpectation_threshold_strict β hβ N u₀ u₁ h₀ h₁ hu θ hθ
  | succ i =>
    exact sourceExpectation_strict β hβ N u₀ u₁ h₀ h₁ hu _
      (response_monotone β hβ (N-(i+1)) θ (i+1))
      (response_strict β hβ (N-(i+1)) θ hθ i)

theorem sourceProbability_integral (β : ℝ) (N i : ℕ) (u θ : ℝ) :
    sourceProbability β N u i θ =
      ∫ x,response β (N-i) θ i x*sourceDensity β N u x ∂unitMeasure :=
  sourceExpectation_integral β N u _

theorem sourceProbability_bounds (β : ℝ) (hβ : 0 < β) (N i : ℕ) (u θ : ℝ) :
    sourceProbability β N u i θ ∈ Icc (0:ℝ) 1 := by
  let H := response β (N-i) θ i
  let w := sourceWeight β N u
  have hw := source_integrable β hβ.le N u
  have hHw := monotone_weighted_integrable H (response_monotone β hβ (N-i) θ i) w hw
  have hz := source_mass_pos β hβ.le N u
  have hp : ∀ x,0 < w x := fun x =>
    mul_pos ((future_positive_antitone β hβ.le N).1 x) (initialFactor_pos β u x)
  have hH := response_bounds β hβ (N-i) θ i
  have hn : 0 ≤ ∫ x,H x*w x ∂unitMeasure := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (hH x).1 (hp x).le
  have hupper : (∫ x,H x*w x ∂unitMeasure) ≤ ∫ x,w x ∂unitMeasure := by
    apply integral_mono hHw hw
    intro x
    exact mul_le_of_le_one_left (hp x).le (hH x).2
  exact ⟨div_nonneg hn hz.le,(div_le_one hz).mpr hupper⟩

#print axioms sourceDensity_positive
#print axioms sourceDensity_normalized
#print axioms sourceDensity_continuous
#print axioms sourceExpectation_integral
#print axioms sourceExpectation_strict_rectangle
#print axioms sourceExpectation_strict
#print axioms sourceExpectation_threshold_strict
#print axioms sourceProbability_strict
#print axioms sourceProbability_integral
#print axioms sourceProbability_bounds

noncomputable def edgeCost (x y : ℝ) := 5*(max (x-y) 0)^2+y

noncomputable def totalCost (u : ℝ) (N : ℕ) (x : ℕ → ℝ) :=
  inputCost u (x 0)+∑ j ∈ Finset.range N,edgeCost (x j) (x (j+1))

theorem totalCost_factorization (β u : ℝ) (N : ℕ) (x : ℕ → ℝ) :
    Real.exp (-β*totalCost u N x) =
      initialFactor β u (x 0)*∏ j ∈ Finset.range N,kernel β (x j) (x (j+1)) := by
  induction N with
  | zero => simp [totalCost,initialFactor]
  | succ N ih =>
    have he : totalCost u (N+1) x = totalCost u N x+edgeCost (x N) (x (N+1)) := by
      simp only [totalCost,Finset.sum_range_succ]
      ring
    rw [he,mul_add,Real.exp_add,ih,Finset.prod_range_succ]
    change (initialFactor β u (x 0)*_)*kernel β (x N) (x (N+1)) = _
    ring

theorem conditional_product_prefix (β : ℝ) (hβ : 0 ≤ β) (N m : ℕ) (x : ℕ → ℝ)
    (hm : m ≤ N) :
    future β N (x 0)*(∏ j ∈ Finset.range m,transition β (N-(j+1)) (x j) (x (j+1))) =
      (∏ j ∈ Finset.range m,kernel β (x j) (x (j+1)))*future β (N-m) (x m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm0 : m ≤ N := by omega
    have hindex : N-m = N-(m+1)+1 := by omega
    calc
      _ = (future β N (x 0)*(∏ j ∈ Finset.range m,transition β (N-(j+1)) (x j) (x (j+1))))*
          transition β (N-(m+1)) (x m) (x (m+1)) := by rw [Finset.prod_range_succ]; ring
      _ = ((∏ j ∈ Finset.range m,kernel β (x j) (x (j+1)))*future β (N-m) (x m))*
          transition β (N-(m+1)) (x m) (x (m+1)) := by rw [ih hm0]
      _ = ((∏ j ∈ Finset.range m,kernel β (x j) (x (j+1)))*kernel β (x m) (x (m+1)))*
          future β (N-(m+1)) (x (m+1)) := by
        rw [hindex]
        unfold transition rowWeight
        field_simp [ne_of_gt ((future_positive_antitone β hβ (N-(m+1)+1)).1 (x m))]
      _ = _ := by rw [Finset.prod_range_succ]

theorem normalized_chain_factorization (β : ℝ) (hβ : 0 ≤ β) (N : ℕ)
    (u : ℝ) (x : ℕ → ℝ) :
    sourceDensity β N u (x 0)*
        (∏ j ∈ Finset.range N,transition β (N-(j+1)) (x j) (x (j+1))) =
      Real.exp (-β*totalCost u N x)/(∫ y,sourceWeight β N u y ∂unitMeasure) := by
  have hp : future β N (x 0)*
      (∏ j ∈ Finset.range N,transition β (N-(j+1)) (x j) (x (j+1))) =
      ∏ j ∈ Finset.range N,kernel β (x j) (x (j+1)) := by
    simpa only [Nat.sub_self,future,mul_one] using conditional_product_prefix β hβ N N x le_rfl
  rw [totalCost_factorization]
  calc
    _ = (initialFactor β u (x 0)/(∫ y,sourceWeight β N u y ∂unitMeasure))*
        (future β N (x 0)*(∏ j ∈ Finset.range N,transition β (N-(j+1)) (x j) (x (j+1)))) := by
      unfold sourceDensity sourceWeight
      ring
    _ = _ := by rw [hp]; ring

#print axioms totalCost_factorization
#print axioms conditional_product_prefix
#print axioms normalized_chain_factorization

instance : IsProbabilityMeasure unitMeasure := ⟨unit_mass⟩

noncomputable def cubeMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => unitMeasure)

instance (n : ℕ) : IsProbabilityMeasure (cubeMeasure n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => unitMeasure)))

noncomputable def cubeIntegral : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0,f => f Fin.elim0
  | n+1,f => ∫ x,cubeIntegral n (fun y => f (Fin.cons x y)) ∂unitMeasure

theorem cubeIntegral_const_mul (n : ℕ) (c : ℝ) (f : (Fin n → ℝ) → ℝ) :
    cubeIntegral n (fun x => c*f x) = c*cubeIntegral n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (∫ x,cubeIntegral n (fun y => c*f (Fin.cons x y)) ∂unitMeasure) = _
    simp_rw [ih,integral_const_mul]
    rfl

theorem cubeIntegral_eq_pi (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (hfi : Integrable f (cubeMeasure n)) :
    cubeIntegral n f = ∫ x,f x ∂cubeMeasure n := by
  induction n with
  | zero =>
    have hf : f = fun _ => f Fin.elim0 := by
      funext x
      congr 1
      funext i
      exact Fin.elim0 i
    rw [hf]
    simp [cubeIntegral]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => unitMeasure) 0
    have hsym := MeasurePreserving.symm e hm
    have he : ∀ z : ℝ × (Fin n → ℝ),e.symm z = Fin.cons z.1 z.2 := by
      intro z
      change (Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) 0 z.1 z.2) = _
      simp only [Fin.insertNth_zero]
      congr 1
    let F : ℝ × (Fin n → ℝ) → ℝ := fun z => f (Fin.cons z.1 z.2)
    have hF : Integrable F (unitMeasure.prod (cubeMeasure n)) := by
      have hh := (hsym.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
      simpa only [Function.comp_def,he,F,cubeMeasure] using hh
    change (∫ x,cubeIntegral n (fun y => f (Fin.cons x y)) ∂unitMeasure) = _
    calc
      _ = ∫ x,∫ y,f (Fin.cons x y) ∂cubeMeasure n ∂unitMeasure := by
        apply integral_congr_ae
        filter_upwards [hF.prod_right_ae] with x hx
        exact ih _ hx
      _ = ∫ z,F z ∂unitMeasure.prod (cubeMeasure n) := integral_integral hF
      _ = ∫ x,f x ∂cubeMeasure (n+1) := by
        simpa only [he,F,cubeMeasure] using hsym.integral_comp' f

noncomputable def tailWeight (β : ℝ) : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0,_,_ => 1
  | n+1,x,y => kernel β x (y 0)*tailWeight β n (y 0) (Fin.tail y)

theorem tailWeight_integral (β : ℝ) (n : ℕ) (x : ℝ) :
    cubeIntegral n (tailWeight β n x) = future β n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change (∫ z,cubeIntegral n (fun y => tailWeight β (n+1) x (Fin.cons z y)) ∂unitMeasure) = _
    simp only [tailWeight,Fin.cons_zero,Fin.tail_cons]
    simp_rw [cubeIntegral_const_mul,ih]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun z => mul_comm _ _)

noncomputable def coordinate {n : ℕ} (x : ℝ) (y : Fin n → ℝ) : ℕ → ℝ
  | 0 => x
  | j+1 => if h : j < n then y ⟨j,h⟩ else 0

theorem coordinate_cons {n : ℕ} (x z : ℝ) (y : Fin n → ℝ) (i : ℕ) :
    coordinate x (Fin.cons z y) (i+1) = coordinate z y i := by
  cases i with
  | zero => simp [coordinate]
  | succ i =>
    by_cases h : i < n
    · have hs : i+1 < n+1 := by omega
      simp only [coordinate,dif_pos h,dif_pos hs]
      exact Fin.cons_succ (α := fun _ : Fin (n+1) => ℝ) z y ⟨i,h⟩
    · have hs : ¬ i+1 < n+1 := by omega
      simp [coordinate,h,hs]

#print axioms cubeIntegral_const_mul
#print axioms cubeIntegral_eq_pi
#print axioms tailWeight_integral
#print axioms coordinate_cons

theorem tailQuery_zero (β : ℝ) (n : ℕ) (x θ : ℝ) :
    cubeIntegral n (fun y => tailWeight β n x y*threshold θ (coordinate x y 0)) =
      future β n x*threshold θ x := by
  have he : (fun y => tailWeight β n x y*threshold θ (coordinate x y 0)) =
      (fun y => threshold θ x*tailWeight β n x y) := by
    funext y
    exact mul_comm _ _
  rw [he,cubeIntegral_const_mul,tailWeight_integral]
  ring

theorem tailQuery_step (β : ℝ) (n i : ℕ) (x θ : ℝ) :
    cubeIntegral (n+1) (fun y => tailWeight β (n+1) x y*threshold θ (coordinate x y (i+1))) =
      ∫ z,kernel β x z*cubeIntegral n (fun y => tailWeight β n z y*threshold θ (coordinate z y i)) ∂unitMeasure := by
  change (∫ z,cubeIntegral n (fun y => tailWeight β (n+1) x (Fin.cons z y)*
    threshold θ (coordinate x (Fin.cons z y) (i+1))) ∂unitMeasure) = _
  simp only [tailWeight,Fin.cons_zero,Fin.tail_cons,coordinate_cons]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  have he : (fun y => (kernel β x z*tailWeight β n z y)*threshold θ (coordinate z y i)) =
      (fun y => kernel β x z*(tailWeight β n z y*threshold θ (coordinate z y i))) := by
    funext y
    ring
  rw [he,cubeIntegral_const_mul]

theorem tailQuery_integral (β : ℝ) (hβ : 0 ≤ β) (n i : ℕ) (θ x : ℝ) (hi : i ≤ n) :
    cubeIntegral n (fun y => tailWeight β n x y*threshold θ (coordinate x y i)) =
      future β n x*response β (n-i) θ i x := by
  induction n generalizing i x with
  | zero =>
    have hi0 : i = 0 := by omega
    subst i
    exact tailQuery_zero β 0 x θ
  | succ n ih =>
    cases i with
    | zero => exact tailQuery_zero β (n+1) x θ
    | succ i =>
      have hin : i ≤ n := by omega
      rw [tailQuery_step]
      have hs : ∀ z,cubeIntegral n (fun y => tailWeight β n z y*threshold θ (coordinate z y i)) =
          future β n z*response β (n-i) θ i z := fun z => ih i z hin
      simp_rw [hs]
      simp only [Nat.succ_sub_succ_eq_sub,response,Nat.sub_add_cancel hin]
      have he : (∫ z,kernel β x z*(future β n z*response β (n-i) θ i z) ∂unitMeasure) =
          ∫ z,response β (n-i) θ i z*rowWeight β (future β n) x z ∂unitMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => by dsimp [rowWeight]; ring)
      rw [he]
      exact (mul_div_cancel₀ _ (ne_of_gt ((future_positive_antitone β hβ (n+1)).1 x))).symm

noncomputable def cubeWeight (β u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :=
  initialFactor β u (x 0)*tailWeight β N (x 0) (Fin.tail x)

theorem cubeWeight_integral (β u : ℝ) (N : ℕ) :
    cubeIntegral (N+1) (cubeWeight β u N) = ∫ x,sourceWeight β N u x ∂unitMeasure := by
  change (∫ x,cubeIntegral N (fun y => cubeWeight β u N (Fin.cons x y)) ∂unitMeasure) = _
  simp only [cubeWeight,Fin.cons_zero,Fin.tail_cons]
  simp_rw [cubeIntegral_const_mul,tailWeight_integral]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => mul_comm _ _)

theorem cubeQuery_integral (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N i : ℕ) (θ : ℝ) (hi : i ≤ N) :
    cubeIntegral (N+1) (fun x => cubeWeight β u N x*
        threshold θ (coordinate (x 0) (Fin.tail x) i)) =
      ∫ x,response β (N-i) θ i x*sourceWeight β N u x ∂unitMeasure := by
  simp only [cubeIntegral,cubeWeight,Fin.cons_zero,Fin.tail_cons]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  have he : (fun y => (initialFactor β u x*tailWeight β N x y)*threshold θ (coordinate x y i)) =
      (fun y => initialFactor β u x*(tailWeight β N x y*threshold θ (coordinate x y i))) := by
    funext y
    ring
  rw [he,cubeIntegral_const_mul,tailQuery_integral β hβ N i θ x hi]
  dsimp [sourceWeight]
  ring

theorem coordinate_get {N : ℕ} (x : Fin (N+1) → ℝ) (i : Fin (N+1)) :
    coordinate (x 0) (Fin.tail x) i = x i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    simp only [Fin.val_succ,coordinate,dif_pos i.isLt]
    rfl

noncomputable def cubeProbability (β u : ℝ) (N i : ℕ) (θ : ℝ) :=
  cubeIntegral (N+1) (fun x => cubeWeight β u N x*threshold θ (coordinate (x 0) (Fin.tail x) i))/
    cubeIntegral (N+1) (cubeWeight β u N)

theorem cubeProbability_eq_source (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N i : ℕ)
    (θ : ℝ) (hi : i ≤ N) : cubeProbability β u N i θ = sourceProbability β N u i θ := by
  unfold cubeProbability sourceProbability sourceExpectation
  rw [cubeQuery_integral β hβ u N i θ hi,cubeWeight_integral]

#print axioms tailQuery_zero
#print axioms tailQuery_step
#print axioms tailQuery_integral
#print axioms cubeWeight_integral
#print axioms cubeQuery_integral
#print axioms coordinate_get
#print axioms cubeProbability_eq_source

noncomputable def tailCost : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ
  | 0,_,_ => 0
  | n+1,x,y => edgeCost x (y 0)+tailCost n (y 0) (Fin.tail y)

noncomputable def finiteCost (u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :=
  inputCost u (x 0)+tailCost N (x 0) (Fin.tail x)

theorem tailWeight_exp (β : ℝ) (n : ℕ) (x : ℝ) (y : Fin n → ℝ) :
    tailWeight β n x y = Real.exp (-β*tailCost n x y) := by
  induction n generalizing x with
  | zero => simp [tailWeight,tailCost]
  | succ n ih =>
    rw [tailWeight,tailCost,mul_add,Real.exp_add,ih]
    rfl

theorem cubeWeight_exp (β u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :
    cubeWeight β u N x = Real.exp (-β*finiteCost u N x) := by
  rw [cubeWeight,tailWeight_exp]
  unfold finiteCost initialFactor
  rw [mul_add,Real.exp_add]

theorem tailCost_sum (n : ℕ) (x : ℝ) (y : Fin n → ℝ) :
    tailCost n x y = ∑ j ∈ Finset.range n,edgeCost (coordinate x y j) (coordinate x y (j+1)) := by
  induction n generalizing x with
  | zero => simp [tailCost]
  | succ n ih =>
    have hy : y = Fin.cons (y 0) (Fin.tail y) := by
      funext i
      induction i using Fin.cases <;> rfl
    rw [hy]
    simp only [tailCost,Fin.cons_zero,Fin.tail_cons]
    rw [ih,Finset.sum_range_succ']
    simp only [coordinate_cons]
    change edgeCost x (y 0) + _ = _ + edgeCost x (y 0)
    ring

theorem finiteCost_eq_totalCost (u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :
    finiteCost u N x = totalCost u N (coordinate (x 0) (Fin.tail x)) := by
  unfold finiteCost totalCost
  rw [tailCost_sum]
  rfl

theorem tailCost_joint_continuous (n : ℕ) :
    Continuous (fun z : ℝ × (Fin n → ℝ) => tailCost n z.1 z.2) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hp : Continuous (fun z : ℝ × (Fin (n+1) → ℝ) => (z.2 0,Fin.tail z.2)) :=
      ((continuous_apply 0).comp continuous_snd).prodMk
        (continuous_pi (fun j => (continuous_apply j.succ).comp continuous_snd))
    have he : Continuous (fun z : ℝ × (Fin (n+1) → ℝ) => edgeCost z.1 (z.2 0)) := by
      unfold edgeCost
      fun_prop
    exact he.add (ih.comp hp)

theorem finiteCost_continuous (u : ℝ) (N : ℕ) : Continuous (finiteCost u N) := by
  have hp : Continuous (fun x : Fin (N+1) → ℝ => (x 0,Fin.tail x)) :=
    (continuous_apply 0).prodMk (continuous_pi (fun j => continuous_apply j.succ))
  have he : Continuous (fun x : Fin (N+1) → ℝ => inputCost u (x 0)) := by
    unfold inputCost
    fun_prop
  exact he.add ((tailCost_joint_continuous N).comp hp)

theorem cubeWeight_continuous (β u : ℝ) (N : ℕ) : Continuous (cubeWeight β u N) := by
  have he : cubeWeight β u N = fun x => Real.exp (-β*finiteCost u N x) := by
    funext x
    exact cubeWeight_exp β u N x
  rw [he]
  exact Real.continuous_exp.comp (continuous_const.mul (finiteCost_continuous u N))

theorem tailCost_nonnegative (n : ℕ) (x : ℝ) (y : Fin n → ℝ)
    (hy : ∀ i,y i ∈ Icc (0:ℝ) 1) : 0 ≤ tailCost n x y := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    have hh := ih (y 0) (Fin.tail y) (fun i => hy i.succ)
    have he : 0 ≤ edgeCost x (y 0) := by
      unfold edgeCost
      nlinarith [(hy 0).1,sq_nonneg (max (x-y 0) 0)]
    exact add_nonneg he hh

theorem finiteCost_nonnegative (u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ)
    (hx : ∀ i,x i ∈ Icc (0:ℝ) 1) : 0 ≤ finiteCost u N x := by
  have htail := tailCost_nonnegative N (x 0) (Fin.tail x) (fun i => hx i.succ)
  have hm : 0 ≤ min (x 0) (1-x 0) := le_min (hx 0).1 (by linarith [(hx 0).2])
  unfold finiteCost inputCost
  linarith [abs_nonneg (u-x 0),(hx 0).1]

theorem cube_unit_ae (n : ℕ) : ∀ᵐ x ∂cubeMeasure n,∀ i,x i ∈ Icc (0:ℝ) 1 := by
  have he : (Icc (0:ℝ) 1 : Set ℝ) =ᵐ[unitMeasure] univ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact propext (iff_of_true hx (mem_univ x))
  have hp := Measure.ae_eq_set_pi (μ := fun _ : Fin n => unitMeasure)
    (I := univ) (fun _ _ => he)
  filter_upwards [hp] with x hx
  have hmem : x ∈ univ.pi (fun _ : Fin n => Icc (0:ℝ) 1) := by
    change univ.pi (fun _ : Fin n => Icc (0:ℝ) 1) x
    rw [hx]
    exact fun i _ => mem_univ (x i)
  exact fun i => hmem i (mem_univ i)

theorem cubeWeight_integrable (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    Integrable (cubeWeight β u N) (cubeMeasure (N+1)) := by
  apply (integrable_const (1:ℝ)).mono' (cubeWeight_continuous β u N).measurable.aestronglyMeasurable
  filter_upwards [cube_unit_ae (N+1)] with x hx
  rw [Real.norm_eq_abs,cubeWeight_exp,abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have hh := mul_nonneg hβ (finiteCost_nonnegative u N x hx)
  nlinarith

theorem cubeQuery_integrable (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N i : ℕ) (θ : ℝ) (hi : i ≤ N) :
    Integrable (fun x => cubeWeight β u N x*threshold θ (coordinate (x 0) (Fin.tail x) i))
      (cubeMeasure (N+1)) := by
  let j : Fin (N+1) := ⟨i,by omega⟩
  have hmeas : Measurable (fun x : Fin (N+1) → ℝ => threshold θ (x j)) :=
    (threshold_monotone θ).measurable.comp (measurable_pi_apply j)
  have hh := (cubeWeight_integrable β hβ u N).bdd_mul (c := 1) hmeas.aestronglyMeasurable (by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hp : θ ≤ x j <;> simp [threshold,hp])
  have he : (fun x : Fin (N+1) → ℝ => threshold θ (x j)*cubeWeight β u N x) =
      (fun x => cubeWeight β u N x*threshold θ (coordinate (x 0) (Fin.tail x) i)) := by
    funext x
    rw [coordinate_get x j]
    ring
  rw [← he]
  exact hh

#print axioms tailWeight_exp
#print axioms cubeWeight_exp
#print axioms tailCost_sum
#print axioms finiteCost_eq_totalCost
#print axioms tailCost_joint_continuous
#print axioms finiteCost_continuous
#print axioms cubeWeight_continuous
#print axioms tailCost_nonnegative
#print axioms finiteCost_nonnegative
#print axioms cube_unit_ae
#print axioms cubeWeight_integrable
#print axioms cubeQuery_integrable

noncomputable def partition (β u : ℝ) (N : ℕ) :=
  ∫ x,Real.exp (-β*finiteCost u N x) ∂cubeMeasure (N+1)

theorem partition_eq_sourceMass (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    partition β u N = ∫ x,sourceWeight β N u x ∂unitMeasure := by
  have he := cubeIntegral_eq_pi (N+1) (cubeWeight β u N) (cubeWeight_integrable β hβ u N)
  rw [cubeWeight_integral] at he
  unfold partition
  simpa only [cubeWeight_exp] using he.symm

theorem partition_positive (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    0 < partition β u N := by
  rw [partition_eq_sourceMass β hβ u N]
  exact source_mass_pos β hβ N u

noncomputable def density (β u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :=
  Real.exp (-β*finiteCost u N x)/partition β u N

theorem density_positive (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :
    0 < density β u N x :=
  div_pos (Real.exp_pos _) (partition_positive β hβ u N)

theorem density_integrable (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    Integrable (density β u N) (cubeMeasure (N+1)) := by
  have he : density β u N = fun x => cubeWeight β u N x/partition β u N := by
    funext x
    rw [density,cubeWeight_exp]
  rw [he]
  exact (cubeWeight_integrable β hβ u N).div_const _

theorem density_normalized (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    (∫ x,density β u N x ∂cubeMeasure (N+1)) = 1 := by
  simp only [density,div_eq_mul_inv,integral_mul_const]
  change partition β u N*(partition β u N)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (partition_positive β hβ u N))

theorem density_eq_chain (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) (x : Fin (N+1) → ℝ) :
    density β u N x = sourceDensity β N u (x 0)*
      ∏ j ∈ Finset.range N,transition β (N-(j+1))
        (coordinate (x 0) (Fin.tail x) j) (coordinate (x 0) (Fin.tail x) (j+1)) := by
  rw [density,finiteCost_eq_totalCost,partition_eq_sourceMass β hβ u N]
  exact (normalized_chain_factorization β hβ N u (coordinate (x 0) (Fin.tail x))).symm

theorem query_pi_integral (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ)
    (i : Fin (N+1)) (θ : ℝ) :
    (∫ x,Real.exp (-β*finiteCost u N x)*threshold θ (x i) ∂cubeMeasure (N+1)) =
      ∫ x,response β (N-i) θ i x*sourceWeight β N u x ∂unitMeasure := by
  have hi : i.val ≤ N := by omega
  have he := cubeIntegral_eq_pi (N+1) _ (cubeQuery_integrable β hβ u N i θ hi)
  rw [cubeQuery_integral β hβ u N i θ hi] at he
  simpa only [cubeWeight_exp,coordinate_get] using he.symm

noncomputable def marginalProbability (β u : ℝ) (N : ℕ) (i : Fin (N+1)) (θ : ℝ) :=
  (∫ x,Real.exp (-β*finiteCost u N x)*threshold θ (x i) ∂cubeMeasure (N+1))/partition β u N

theorem marginalProbability_eq_source (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ)
    (i : Fin (N+1)) (θ : ℝ) :
    marginalProbability β u N i θ = sourceProbability β N u i θ := by
  unfold marginalProbability sourceProbability sourceExpectation
  rw [query_pi_integral β hβ u N i θ,partition_eq_sourceMass β hβ u N]

theorem marginalProbability_integral (β u : ℝ) (N : ℕ) (i : Fin (N+1)) (θ : ℝ) :
    marginalProbability β u N i θ =
      ∫ x,density β u N x*threshold θ (x i) ∂cubeMeasure (N+1) := by
  unfold marginalProbability density
  simp_rw [div_mul_eq_mul_div,div_eq_mul_inv]
  rw [integral_mul_const]

theorem marginalProbability_strict (β : ℝ) (hβ : 0 < β) (N : ℕ) (i : Fin (N+1))
    (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Icc (0:ℝ) 1) (h₁ : u₁ ∈ Icc (0:ℝ) 1)
    (hu : u₀ < u₁) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    marginalProbability β u₀ N i θ < marginalProbability β u₁ N i θ := by
  rw [marginalProbability_eq_source β hβ.le,marginalProbability_eq_source β hβ.le]
  exact sourceProbability_strict β hβ N i (by omega) u₀ u₁ h₀ h₁ hu θ hθ

#print axioms partition_eq_sourceMass
#print axioms partition_positive
#print axioms density_positive
#print axioms density_integrable
#print axioms density_normalized
#print axioms density_eq_chain
#print axioms query_pi_integral
#print axioms marginalProbability_eq_source
#print axioms marginalProbability_integral
#print axioms marginalProbability_strict

noncomputable def law (β u : ℝ) (N : ℕ) : Measure (Fin (N+1) → ℝ) :=
  (cubeMeasure (N+1)).withDensity (fun x => ENNReal.ofReal (density β u N x))

theorem law_probability (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ) :
    IsProbabilityMeasure (law β u N) := by
  constructor
  rw [law,withDensity_apply',Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal (density_integrable β hβ u N)
    (Filter.Eventually.of_forall (fun x => (density_positive β hβ u N x).le))]
  rw [density_normalized β hβ u N]
  exact ENNReal.ofReal_one

theorem marginalProbability_eq_setIntegral (β u : ℝ) (N : ℕ) (i : Fin (N+1)) (θ : ℝ) :
    marginalProbability β u N i θ =
      ∫ x in {x : Fin (N+1) → ℝ | θ ≤ x i},density β u N x ∂cubeMeasure (N+1) := by
  have hs : MeasurableSet {x : Fin (N+1) → ℝ | θ ≤ x i} :=
    (isClosed_le continuous_const (continuous_apply i)).measurableSet
  rw [marginalProbability_integral]
  have he : (fun x : Fin (N+1) → ℝ => density β u N x*threshold θ (x i)) =
      ({x : Fin (N+1) → ℝ | θ ≤ x i}).indicator (density β u N) := by
    funext x
    by_cases hx : θ ≤ x i <;> simp [threshold,Set.indicator,hx]
  rw [he,integral_indicator hs]

theorem law_event_eq_marginalProbability (β : ℝ) (hβ : 0 ≤ β) (u : ℝ) (N : ℕ)
    (i : Fin (N+1)) (θ : ℝ) :
    (law β u N).real {x : Fin (N+1) → ℝ | θ ≤ x i} = marginalProbability β u N i θ := by
  have hs : MeasurableSet {x : Fin (N+1) → ℝ | θ ≤ x i} :=
    (isClosed_le continuous_const (continuous_apply i)).measurableSet
  rw [marginalProbability_eq_setIntegral,Measure.real_def,law,withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (density_positive β hβ u N x).le))
    (density_integrable β hβ u N).integrableOn.aestronglyMeasurable).symm

theorem law_event_strict (β : ℝ) (hβ : 0 < β) (N : ℕ) (i : Fin (N+1))
    (u₀ u₁ : ℝ) (h₀ : u₀ ∈ Icc (0:ℝ) 1) (h₁ : u₁ ∈ Icc (0:ℝ) 1)
    (hu : u₀ < u₁) (θ : ℝ) (hθ : θ ∈ Ioo (0:ℝ) 1) :
    (law β u₀ N).real {x : Fin (N+1) → ℝ | θ ≤ x i} <
      (law β u₁ N).real {x : Fin (N+1) → ℝ | θ ≤ x i} := by
  rw [law_event_eq_marginalProbability β hβ.le,law_event_eq_marginalProbability β hβ.le]
  exact marginalProbability_strict β hβ N i u₀ u₁ h₀ h₁ hu θ hθ

#print axioms law_probability
#print axioms marginalProbability_eq_setIntegral
#print axioms law_event_eq_marginalProbability
#print axioms law_event_strict

theorem totalCost_expanded (u : ℝ) (N : ℕ) (x : ℕ → ℝ) :
    totalCost u N x = 30*min (x 0) (1-x 0)+10*|u-x 0|+
      (∑ j ∈ Finset.range (N+1),x j)+5*∑ j ∈ Finset.range N,(max (x j-x (j+1)) 0)^2 := by
  simp only [totalCost,inputCost,edgeCost,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_range_succ']
  ring

#print axioms totalCost_expanded

end MSROrdemKernel
