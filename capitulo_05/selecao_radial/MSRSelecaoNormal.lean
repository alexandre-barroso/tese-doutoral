import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Pointwise

namespace MSRSelecaoNormal
noncomputable section

abbrev Five := EuclideanSpace ℝ (Fin 5)

def vector (a b c d e : ℝ) : Five := WithLp.toLp 2 ![a,b,c,d,e]

def fifthScale (frobenius : Bool) : ℝ := if frobenius then Real.sqrt 2 / 2 else 1

theorem fifthScale_pos (f : Bool) : 0 < fifthScale f := by
  cases f <;> simp [fifthScale]

def scale (σ : ℝ) (f : Bool) : Five →ₗ[ℝ] Five where
  toFun x := vector (σ*x 0) (σ*x 1) (σ*x 2) (σ*x 3) (σ*fifthScale f*x 4)
  map_add' x y := by ext i; fin_cases i <;> simp [vector] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [vector] <;> ring

theorem scale_surjective (σ : ℝ) (f : Bool) (hσ : 0 < σ) : Function.Surjective (scale σ f) := by
  intro x
  refine ⟨vector (x 0/σ) (x 1/σ) (x 2/σ) (x 3/σ) (x 4/(σ*fifthScale f)), ?_⟩
  have hs := ne_of_gt hσ
  have ht := ne_of_gt (fifthScale_pos f)
  ext i
  fin_cases i <;> simp [scale, vector] <;> field_simp

def normalLaw (σ : ℝ) (f : Bool) : Measure Five :=
  (stdGaussian Five).map (scale σ f)

theorem gaussianReal_open : (gaussianReal 0 1).IsOpenPosMeasure :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

theorem stdGaussian_open : (stdGaussian Five).IsOpenPosMeasure := by
  letI := gaussianReal_open
  have h := (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.isOpenPosMeasure_map
    (EuclideanSpace.equiv (Fin 5) ℝ).symm.surjective
    (μ := Measure.pi fun (_ : Fin 5) => gaussianReal 0 1)
  have heq : (Measure.pi fun (_ : Fin 5) => gaussianReal 0 1).map
      ((EuclideanSpace.equiv (Fin 5) ℝ).symm) = stdGaussian Five :=
    map_pi_eq_stdGaussian
  rwa [heq] at h

theorem normalLaw_open (σ : ℝ) (f : Bool) (hσ : 0 < σ) :
    (normalLaw σ f).IsOpenPosMeasure := by
  letI := stdGaussian_open
  exact (scale σ f).continuous_of_finiteDimensional.isOpenPosMeasure_map
    (scale_surjective σ f hσ)

theorem normalLaw_isProbability (σ : ℝ) (f : Bool) : IsProbabilityMeasure (normalLaw σ f) := by
  exact Measure.isProbabilityMeasure_map (scale σ f).continuous_of_finiteDimensional.measurable.aemeasurable

def canonical (f : Bool) : Five →ₗ[ℝ] Five where
  toFun x := if f then
    vector ((1822279*x 2+323904*x 3+1121904*Real.sqrt 2*x 4)/2437817)
      ((-202944*x 2-2324039*x 3+500304*Real.sqrt 2*x 4)/2437817)
      (x 0) (x 1)
      ((1136016*Real.sqrt 2*x 2-467376*Real.sqrt 2*x 3-1710265*x 4)/2437817)
    else vector ((103*x 2+570*x 3-990*x 4)/1147)
      ((1110*x 2+185*x 3+222*x 4)/1147) (x 0) (x 1)
      ((270*x 2-978*x 3-535*x 4)/1147)
  map_add' x y := by cases f <;> ext i <;> fin_cases i <;> simp [vector] <;> ring
  map_smul' r x := by cases f <;> ext i <;> fin_cases i <;> simp [vector] <;> ring

theorem canonical_norm_sq (f : Bool) (x : Five) : ‖canonical f x‖^2 = ‖x‖^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  cases f <;> simp [canonical, vector, Fin.sum_univ_succ]
  · ring
  · ring_nf
    norm_num [Real.sq_sqrt]
    ring

def canonicalIsometry (f : Bool) : Five →ₗᵢ[ℝ] Five :=
  { canonical f with norm_map' := fun x => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (canonical_norm_sq f x) }

def rotation (f : Bool) : Five ≃ₗᵢ[ℝ] Five :=
  (canonicalIsometry f).toLinearIsometryEquiv rfl

theorem rotation_gaussian (f : Bool) : (stdGaussian Five).map (rotation f) = stdGaussian Five :=
  stdGaussian_map (rotation f)

def transfer (f : Bool) : Five →ₗ[ℝ] Five where
  toFun x := if f then
    vector ((1822279*x 2+323904*x 3+2243808*x 4)/2437817)
      ((-202944*x 2-2324039*x 3+1000608*x 4)/2437817)
      (x 0) (x 1) ((1136016*x 2-467376*x 3-1710265*x 4)/2437817)
    else vector ((103*x 2+570*x 3-990*x 4)/1147)
      ((1110*x 2+185*x 3+222*x 4)/1147) (x 0) (x 1)
      ((270*x 2-978*x 3-535*x 4)/1147)
  map_add' x y := by cases f <;> ext i <;> fin_cases i <;> simp [vector] <;> ring
  map_smul' r x := by cases f <;> ext i <;> fin_cases i <;> simp [vector] <;> ring

theorem transfer_scale (σ : ℝ) (f : Bool) (x : Five) :
    transfer f (scale σ f x) = scale σ f (rotation f x) := by
  have hroot : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  cases f <;> ext i <;> fin_cases i <;>
    simp [transfer, scale, rotation, canonicalIsometry, canonical, vector, fifthScale]
  all_goals ring_nf
  all_goals norm_num [Real.sq_sqrt]
  all_goals ring

theorem transfer_normalLaw (σ : ℝ) (f : Bool) :
    (normalLaw σ f).map (transfer f) = normalLaw σ f := by
  unfold normalLaw
  rw [Measure.map_map (transfer f).continuous_of_finiteDimensional.measurable
    (scale σ f).continuous_of_finiteDimensional.measurable]
  have heq : (transfer f) ∘ (scale σ f) = (scale σ f) ∘ (rotation f) := by
    funext x
    exact transfer_scale σ f x
  rw [heq, ← Measure.map_map (scale σ f).continuous_of_finiteDimensional.measurable
    (rotation f).continuous.measurable, rotation_gaussian]

def firstEvent : Set Five := {x | -1 < x 0+x 1+2*x 4 ∧ 19 < x 1+2*x 4 ∧ -18 < x 0+2*x 4}

def secondEvent : Set Five := {x | -3 < x 2 ∧ 14 < x 2-x 3 ∧ 15 < -x 3-2*x 4}

theorem firstEvent_selection (x : Five) : x ∈ firstEvent ↔
    0 < 1+x 0+x 1+2*x 4 ∧
    20+x 0 < 1+x 0+x 1+2*x 4 ∧ -17+x 1 < 1+x 0+x 1+2*x 4 := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,by linarith⟩

theorem secondEvent_selection (x : Five) : x ∈ secondEvent ↔
    0 < 3+x 2 ∧ 17+x 3 < 3+x 2 ∧ 18+x 2+x 3+2*x 4 < 3+x 2 := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨by linarith,by linarith,by linarith⟩

def margin (f : Bool) : ℝ := if f then 453738/2437817 else 68/31

theorem margin_pos (f : Bool) : 0 < margin f := by cases f <;> norm_num [margin]

def gapEvent (f : Bool) : Set Five := firstEvent ∩ {x | x 1+2*x 4 < 19+margin f}

theorem firstEvent_open : IsOpen firstEvent := by
  have h₁ : IsOpen {x : Five | -1 < x 0+x 1+2*x 4} := isOpen_lt continuous_const (by fun_prop)
  have h₂ : IsOpen {x : Five | 19 < x 1+2*x 4} := isOpen_lt continuous_const (by fun_prop)
  have h₃ : IsOpen {x : Five | -18 < x 0+2*x 4} := isOpen_lt continuous_const (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

theorem secondEvent_open : IsOpen secondEvent := by
  have h₁ : IsOpen {x : Five | -3 < x 2} := isOpen_lt continuous_const (by fun_prop)
  have h₂ : IsOpen {x : Five | 14 < x 2-x 3} := isOpen_lt continuous_const (by fun_prop)
  have h₃ : IsOpen {x : Five | 15 < -x 3-2*x 4} := isOpen_lt continuous_const (by fun_prop)
  exact h₁.inter (h₂.inter h₃)

theorem gapEvent_open (f : Bool) : IsOpen (gapEvent f) :=
  firstEvent_open.inter (isOpen_lt (by fun_prop) (by fun_prop))

theorem secondEvent_nonempty : secondEvent.Nonempty := by
  refine ⟨vector 0 0 20 0 (-8), ?_⟩
  change (-3 : ℝ) < 20 ∧ 14 < 20-0 ∧ 15 < -0-2*(-8)
  norm_num

theorem gapEvent_nonempty (f : Bool) : (gapEvent f).Nonempty := by
  refine ⟨vector 0 (19+margin f/2) 0 0 0, ?_⟩
  have hm := margin_pos f
  change ((-1 : ℝ) < 0+(19+margin f/2)+2*0 ∧
    19 < (19+margin f/2)+2*0 ∧ -18 < 0+2*0) ∧ (19+margin f/2)+2*0 < 19+margin f
  repeat' constructor
  all_goals linarith

theorem transfer_strong_inclusion (f : Bool) (x : Five) (hx : x ∈ secondEvent) :
    transfer f x ∈ firstEvent ∧ 19+margin f < (transfer f x) 1+2*(transfer f x) 4 := by
  rcases hx with ⟨h₁,h₂,h₃⟩
  cases f <;> simp [firstEvent, transfer, vector, margin]
  all_goals repeat' constructor
  all_goals linarith

theorem transfer_surjective (f : Bool) : Function.Surjective (transfer f) := by
  intro x
  obtain ⟨z, hz⟩ := scale_surjective 1 f (by norm_num) x
  refine ⟨scale 1 f ((rotation f).symm z), ?_⟩
  rw [transfer_scale]
  simpa using hz

theorem strict_comparison (μ : Measure Five) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : Bool) (hpres : μ.map (transfer f) = μ) : μ secondEvent < μ firstEvent := by
  let U := (transfer f) ⁻¹' gapEvent f
  have hUopen : IsOpen U := (gapEvent_open f).preimage (transfer f).continuous_of_finiteDimensional
  have hUne : U.Nonempty := by
    obtain ⟨y,hy⟩ := gapEvent_nonempty f
    obtain ⟨x,hx⟩ := transfer_surjective f y
    exact ⟨x, by change transfer f x ∈ gapEvent f; rwa [hx]⟩
  have hUpos : 0 < μ U := hUopen.measure_pos μ hUne
  have hdisj : Disjoint secondEvent U := by
    rw [disjoint_left]
    intro x hx hu
    have hs := (transfer_strong_inclusion f x hx).2
    exact (not_lt_of_ge hs.le) hu.2
  have hsub : secondEvent ∪ U ⊆ (transfer f) ⁻¹' firstEvent := by
    intro x hx
    rcases hx with hx | hx
    · exact (transfer_strong_inclusion f x hx).1
    · exact hx.1
  have hpre : μ ((transfer f) ⁻¹' firstEvent) = μ firstEvent := by
    have h := congrArg (fun ν : Measure Five => ν firstEvent) hpres
    rwa [Measure.map_apply (transfer f).continuous_of_finiteDimensional.measurable firstEvent_open.measurableSet] at h
  calc
    μ secondEvent < μ secondEvent + μ U := ENNReal.lt_add_right (measure_ne_top μ _) hUpos.ne'
    _ = μ (secondEvent ∪ U) := (measure_union hdisj hUopen.measurableSet).symm
    _ ≤ μ ((transfer f) ⁻¹' firstEvent) := measure_mono hsub
    _ = μ firstEvent := hpre

theorem normal_reversal_all_scales (σ : ℝ) (hσ : 0 < σ) (f : Bool) :
    0 < normalLaw σ f secondEvent ∧ normalLaw σ f secondEvent < normalLaw σ f firstEvent := by
  letI := normalLaw_open σ f hσ
  letI := normalLaw_isProbability σ f
  exact ⟨secondEvent_open.measure_pos _ secondEvent_nonempty,
    strict_comparison (normalLaw σ f) f (transfer_normalLaw σ f)⟩

theorem normalLaw_independent_coordinates (σ : ℝ) (f : Bool) :
    normalLaw σ f = (Measure.pi fun (_ : Fin 5) => gaussianReal 0 1).map
      (fun z => scale σ f (WithLp.toLp 2 z)) := by
  unfold normalLaw
  rw [← map_pi_eq_stdGaussian]
  rw [Measure.map_map (scale σ f).continuous_of_finiteDimensional.measurable]
  · rfl
  · exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.measurable

abbrev Sphere := Metric.sphere (0 : Five) 1

instance sphere_nonempty : Nonempty Sphere := by
  refine ⟨⟨vector 1 0 0 0 0, ?_⟩⟩
  change dist (vector 1 0 0 0 0) 0 = 1
  rw [dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  norm_num [vector, Fin.sum_univ_succ]

def sphereRotation (e : Five ≃ₗᵢ[ℝ] Five) : Sphere ≃ᵐ Sphere where
  toFun u := ⟨e u, by simpa only [Metric.mem_sphere, dist_zero_right, e.norm_map] using u.property⟩
  invFun u := ⟨e.symm u, by simpa only [Metric.mem_sphere, dist_zero_right, e.symm.norm_map] using u.property⟩
  left_inv u := by apply Subtype.ext; exact e.symm_apply_apply u
  right_inv u := by apply Subtype.ext; exact e.apply_symm_apply u
  measurable_toFun := by
    change Measurable (fun u : Sphere => (⟨e u, _⟩ : Sphere))
    fun_prop
  measurable_invFun := by
    change Measurable (fun u : Sphere => (⟨e.symm u, _⟩ : Sphere))
    fun_prop

theorem sector_rotation (e : Five ≃ₗᵢ[ℝ] Five) (s : Set Sphere) :
    Ioo (0:ℝ) 1 • Subtype.val '' (sphereRotation e ⁻¹' s) =
      e ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' s) := by
  ext x
  constructor
  · rintro ⟨r,hr,y,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨r,hr,e u,⟨sphereRotation e u,hu,rfl⟩, (e.map_smul r u).symm⟩
  · rintro ⟨r,hr,y,⟨u,hu,rfl⟩,hx⟩
    refine ⟨r,hr,e.symm u,⟨(sphereRotation e).symm u, ?_, rfl⟩, ?_⟩
    · change sphereRotation e ((sphereRotation e).symm u) ∈ s
      simpa using hu
    · apply e.injective
      simpa using hx

theorem sphereRaw_invariant (e : Five ≃ₗᵢ[ℝ] Five) :
    (volume : Measure Five).toSphere.map (sphereRotation e) = (volume : Measure Five).toSphere := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (sphereRotation e).measurable hs,
    (volume : Measure Five).toSphere_apply' ((sphereRotation e).measurable hs),
    (volume : Measure Five).toSphere_apply' hs,
    sector_rotation]
  have h := congrArg (fun μ : Measure Five => μ (Ioo (0:ℝ) 1 • Subtype.val '' s)) e.measurePreserving.map_eq
  have hmap := e.toHomeomorph.toMeasurableEquiv.map_apply
    (μ := (volume : Measure Five)) (Ioo (0:ℝ) 1 • Subtype.val '' s)
  change ((volume : Measure Five).map e) (Ioo (0:ℝ) 1 • Subtype.val '' s) =
    volume (e ⁻¹' (Ioo (0:ℝ) 1 • Subtype.val '' s)) at hmap
  rw [hmap] at h
  rw [h]

def sphereFinite : FiniteMeasure Sphere := ⟨(volume : Measure Five).toSphere, inferInstance⟩

theorem sphereFinite_nonzero : sphereFinite ≠ 0 := by
  intro h
  have heq : (volume : Measure Five).toSphere = 0 := congrArg FiniteMeasure.toMeasure h
  exact (volume : Measure Five).toSphere_ne_zero heq

def angular : ProbabilityMeasure Sphere := sphereFinite.normalize

theorem angular_invariant (e : Five ≃ₗᵢ[ℝ] Five) :
    (angular : Measure Sphere).map (sphereRotation e) = angular := by
  change Measure.map _ (sphereFinite.normalize : Measure Sphere) = (sphereFinite.normalize : Measure Sphere)
  rw [sphereFinite.toMeasure_normalize_eq_of_nonzero sphereFinite_nonzero]
  rw [Measure.map_smul]
  change sphereFinite.mass⁻¹ • ((volume : Measure Five).toSphere.map (sphereRotation e)) = _
  rw [sphereRaw_invariant]
  rfl

theorem angular_open_positive {s : Set Sphere} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < (angular : Measure Sphere) s := by
  have hraw : 0 < (volume : Measure Five).toSphere s := hs.measure_pos _ hne
  change 0 < (sphereFinite.normalize : Measure Sphere) s
  rw [sphereFinite.toMeasure_normalize_eq_of_nonzero sphereFinite_nonzero, Measure.smul_apply]
  have hm : sphereFinite.mass ≠ 0 := sphereFinite.mass_nonzero_iff.mpr sphereFinite_nonzero
  have hc : (0 : ℝ≥0∞) < (sphereFinite.mass⁻¹ : ℝ≥0) :=
    ENNReal.coe_pos.mpr (inv_pos.mpr (bot_lt_iff_ne_bot.mpr hm))
  exact ENNReal.mul_pos hc.ne' hraw.ne'

def axis (f : Bool) : Five := vector 0 1 0 0 (2*fifthScale f)

def k (f : Bool) : ℝ := ‖axis f‖

def L (f : Bool) (z : Five) : ℝ := (scale 1 f z) 1+2*(scale 1 f z) 4

theorem k_sq (f : Bool) : (k f)^2 = 1+4*(fifthScale f)^2 := by
  rw [k, EuclideanSpace.real_norm_sq_eq]
  simp [axis, vector, Fin.sum_univ_succ]
  ring

theorem k_pos (f : Bool) : 0 < k f := by
  have h := k_sq f
  have ht := sq_nonneg (fifthScale f)
  have hn : 0 ≤ k f := norm_nonneg _
  nlinarith

theorem L_eq_inner (f : Bool) (z : Five) : L f z = inner ℝ (axis f) z := by
  simp [L, scale, axis, vector, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

theorem L_bound (f : Bool) (z : Five) : L f z ≤ k f * ‖z‖ := by
  rw [L_eq_inner]
  exact real_inner_le_norm _ _

theorem level_witness (f : Bool) (r h : ℝ) (hr : 0 < r) (hh : 0 < h)
    (hhr : h < k f*r) :
    ∃ z : Five, ‖z‖ = r ∧ L f z = h ∧ (scale 1 f z) 0 = 0 ∧ 0 ≤ (scale 1 f z) 4 := by
  have hk := k_pos f
  have hkn := ne_of_gt hk
  have hdiv : h/k f < r := (div_lt_iff₀ hk).2 (by simpa [mul_comm] using hhr)
  have hsq : (h/k f)^2 < r^2 := (sq_lt_sq₀ (by positivity) hr.le).2 hdiv
  have hrad : 0 ≤ r^2-h^2/(k f)^2 := by rw [div_pow] at hsq; linarith
  let z := vector 0 (h/(k f)^2) (Real.sqrt (r^2-h^2/(k f)^2)) 0 (2*fifthScale f*h/(k f)^2)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [z, vector, Fin.sum_univ_succ]
    simp
    rw [Real.sq_sqrt hrad]
    calc
      _ = r^2+h^2*(1+4*(fifthScale f)^2-(k f)^2)/((k f)^2)^2 := by field_simp; ring
      _ = r^2 := by rw [k_sq]; ring
  · change 1*(h/(k f)^2)+2*(1*fifthScale f*(2*fifthScale f*h/(k f)^2)) = h
    simp only [one_mul]
    calc
      _ = h*(1+4*(fifthScale f)^2)/(k f)^2 := by ring
      _ = h := by rw [← k_sq]; field_simp
  · change 1*(0:ℝ) = 0
    ring
  · change 0 ≤ 1*fifthScale f*(2*fifthScale f*h/(k f)^2)
    have ht := fifthScale_pos f
    positivity

theorem direction_of_norm (f : Bool) (r : ℝ) (hr : 0 < r) (z : Five) (hz : ‖z‖ = r) :
    ∃ u : Sphere, scale r f u = scale 1 f z := by
  have hrn := ne_of_gt hr
  have hm : ‖r⁻¹ • z‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, hz]; field_simp
  let u : Sphere := ⟨r⁻¹ • z, by simpa only [Metric.mem_sphere, dist_zero_right] using hm⟩
  refine ⟨u, ?_⟩
  ext i
  fin_cases i <;> simp [u, scale, vector] <;> field_simp

def dx (f : Bool) : ℝ := 19/k f

theorem gap_on_sphere (f : Bool) (r : ℝ) (hr : dx f < r) :
    ∃ u : Sphere, scale r f u ∈ gapEvent f := by
  have hk := k_pos f
  have hd : 0 < dx f := div_pos (by norm_num) hk
  have hrr : 0 < r := lt_trans hd hr
  have hkr : 19 < k f*r := by simpa [mul_comm] using (div_lt_iff₀ hk).1 hr
  have hm := margin_pos f
  obtain ⟨h,hlo,hhi⟩ := exists_between (lt_min (by linarith : (19:ℝ) < 19+margin f) hkr)
  obtain ⟨z,hzr,hzl,hza,hze⟩ := level_witness f r h hrr (by linarith) (lt_of_lt_of_le hhi (min_le_right _ _))
  obtain ⟨u,hu⟩ := direction_of_norm f r hrr z hzr
  refine ⟨u, ?_⟩
  rw [hu]
  change ((-1 < (scale 1 f z) 0+(scale 1 f z) 1+2*(scale 1 f z) 4) ∧
    19 < (scale 1 f z) 1+2*(scale 1 f z) 4 ∧ -18 < (scale 1 f z) 0+2*(scale 1 f z) 4) ∧
    (scale 1 f z) 1+2*(scale 1 f z) 4 < 19+margin f
  dsimp [L] at hzl
  repeat' constructor
  all_goals linarith [lt_of_lt_of_le hhi (min_le_left _ _)]

theorem scale_radius (r : ℝ) (f : Bool) (u : Five) :
    scale r f u = scale 1 f (r • u) := by
  ext i
  fin_cases i <;> simp [scale, vector] <;> ring

def firstSection (f : Bool) (r : ℝ) : Set Sphere := {u | scale r f u ∈ firstEvent}
def secondSection (f : Bool) (r : ℝ) : Set Sphere := {u | scale r f u ∈ secondEvent}
def gapSection (f : Bool) (r : ℝ) : Set Sphere :=
  (sphereRotation (rotation f)) ⁻¹' firstSection f r \ secondSection f r

theorem firstSection_empty (f : Bool) (r : ℝ) (hr : 0 ≤ r) (hd : r ≤ dx f) :
    firstSection f r = ∅ := by
  ext u
  constructor
  · intro hu
    exfalso
    have hn : ‖(u : Five)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    have hnr : ‖r • (u : Five)‖ = r := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hn, mul_one]
    have hL : 19 < L f (r • (u : Five)) := by
      change 19 < (scale 1 f (r • (u : Five))) 1+2*(scale 1 f (r • (u : Five))) 4
      rw [← scale_radius]
      exact hu.2.1
    have hb := L_bound f (r • (u : Five))
    rw [hnr] at hb
    have hd' : r*k f ≤ 19 := (le_div_iff₀ (k_pos f)).1 hd
    nlinarith
  · intro hu
    cases hu

theorem angular_preimage (e : Five ≃ₗᵢ[ℝ] Five) {s : Set Sphere} (hs : MeasurableSet s) :
    (angular : Measure Sphere) (sphereRotation e ⁻¹' s) = (angular : Measure Sphere) s := by
  have h := congrArg (fun μ : Measure Sphere => μ s) (angular_invariant e)
  rwa [Measure.map_apply (sphereRotation e).measurable hs] at h

theorem gapSection_measurable (f : Bool) (r : ℝ) : MeasurableSet (gapSection f r) := by
  have h : Continuous (fun u : Sphere => scale r f u) :=
    (scale r f).continuous_of_finiteDimensional.comp continuous_subtype_val
  exact ((sphereRotation (rotation f)).measurable
    (firstEvent_open.preimage h).measurableSet).diff
      (secondEvent_open.preimage h).measurableSet

theorem gapSection_positive_iff (f : Bool) (r : ℝ) (hr : 0 ≤ r) :
    0 < (angular : Measure Sphere) (gapSection f r) ↔ dx f < r := by
  constructor
  · intro h
    by_contra hd
    have he := firstSection_empty f r hr (not_lt.mp hd)
    simp [gapSection, he] at h
  · intro hd
    let G : Set Sphere := {u | scale r f u ∈ gapEvent f}
    have hGopen : IsOpen G := (gapEvent_open f).preimage
      ((scale r f).continuous_of_finiteDimensional.comp continuous_subtype_val)
    have hGne : G.Nonempty := gap_on_sphere f r hd
    have hGpos := angular_open_positive hGopen hGne
    have hpre : (angular : Measure Sphere) (sphereRotation (rotation f) ⁻¹' G) =
        (angular : Measure Sphere) G := angular_preimage (rotation f) hGopen.measurableSet
    have hsub : sphereRotation (rotation f) ⁻¹' G ⊆ gapSection f r := by
      intro u hu
      change scale r f (rotation f (u : Five)) ∈ gapEvent f at hu
      refine ⟨hu.1, ?_⟩
      intro hw
      have hb := (transfer_strong_inclusion f (scale r f (u : Five)) hw).2
      rw [transfer_scale] at hb
      exact (not_lt_of_ge hb.le) hu.2
    calc
      0 < (angular : Measure Sphere) G := hGpos
      _ = (angular : Measure Sphere) (sphereRotation (rotation f) ⁻¹' G) := hpre.symm
      _ ≤ (angular : Measure Sphere) (gapSection f r) := measure_mono hsub

def radialPoint (f : Bool) (p : ℝ≥0 × Sphere) : Five := scale p.1 f p.2

theorem radialPoint_continuous (f : Bool) : Continuous (radialPoint f) := by
  have h : Continuous (fun p : ℝ≥0 × Sphere => (fun i => (radialPoint f p).ofLp i)) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [radialPoint, scale, vector] <;> fun_prop
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp h

def radialLaw (f : Bool) (ν : Measure ℝ≥0) : Measure Five :=
  (ν.prod (angular : Measure Sphere)).map (radialPoint f)

def productRotation (f : Bool) : (ℝ≥0 × Sphere) → (ℝ≥0 × Sphere) :=
  Prod.map id (sphereRotation (rotation f))

theorem productRotation_preserves (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    MeasurePreserving (productRotation f) (ν.prod angular) (ν.prod angular) :=
  (MeasurePreserving.id ν).prod
    ⟨(sphereRotation (rotation f)).measurable, angular_invariant (rotation f)⟩

theorem radialLaw_invariant (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    (radialLaw f ν).map (transfer f) = radialLaw f ν := by
  unfold radialLaw
  rw [Measure.map_map (transfer f).continuous_of_finiteDimensional.measurable
    (radialPoint_continuous f).measurable]
  have heq : (transfer f) ∘ (radialPoint f) = (radialPoint f) ∘ (productRotation f) := by
    funext p
    exact transfer_scale p.1 f p.2
  rw [heq, ← Measure.map_map (radialPoint_continuous f).measurable
    (productRotation_preserves f ν).measurable, (productRotation_preserves f ν).map_eq]

theorem radialLaw_probability (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (radialLaw f ν) :=
  Measure.isProbabilityMeasure_map (radialPoint_continuous f).measurable.aemeasurable

def jointFirst (f : Bool) : Set (ℝ≥0 × Sphere) := radialPoint f ⁻¹' firstEvent
def jointSecond (f : Bool) : Set (ℝ≥0 × Sphere) := radialPoint f ⁻¹' secondEvent
def jointBefore (f : Bool) : Set (ℝ≥0 × Sphere) := productRotation f ⁻¹' jointFirst f
def jointGap (f : Bool) : Set (ℝ≥0 × Sphere) := jointBefore f \ jointSecond f

theorem jointFirst_measurable (f : Bool) : MeasurableSet (jointFirst f) :=
  (radialPoint_continuous f).measurable firstEvent_open.measurableSet

theorem jointSecond_measurable (f : Bool) : MeasurableSet (jointSecond f) :=
  (radialPoint_continuous f).measurable secondEvent_open.measurableSet

theorem jointBefore_measurable (f : Bool) : MeasurableSet (jointBefore f) := by
  exact (measurable_id.prodMap (sphereRotation (rotation f)).measurable) (jointFirst_measurable f)

theorem jointGap_measurable (f : Bool) : MeasurableSet (jointGap f) :=
  (jointBefore_measurable f).diff (jointSecond_measurable f)

theorem jointSecond_subset (f : Bool) : jointSecond f ⊆ jointBefore f := by
  intro p hp
  have h := (transfer_strong_inclusion f (radialPoint f p) hp).1
  rw [radialPoint, transfer_scale] at h
  exact h

theorem radial_gap_sum (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν firstEvent = radialLaw f ν secondEvent + (ν.prod angular) (jointGap f) := by
  have hpre := (productRotation_preserves f ν).measure_preimage (jointFirst_measurable f).nullMeasurableSet
  have hunion : jointSecond f ∪ jointGap f = jointBefore f := by
    ext p
    constructor
    · rintro (hp|hp)
      · exact jointSecond_subset f hp
      · exact hp.1
    · intro hp
      by_cases hs : p ∈ jointSecond f
      · exact Or.inl hs
      · exact Or.inr ⟨hp,hs⟩
  have hdisj : Disjoint (jointSecond f) (jointGap f) := disjoint_sdiff_self_right
  change ((ν.prod angular).map (radialPoint f)) firstEvent =
    ((ν.prod angular).map (radialPoint f)) secondEvent + (ν.prod angular) (jointGap f)
  rw [Measure.map_apply (radialPoint_continuous f).measurable firstEvent_open.measurableSet,
    Measure.map_apply (radialPoint_continuous f).measurable secondEvent_open.measurableSet]
  change (ν.prod angular) (jointFirst f) = (ν.prod angular) (jointSecond f) + (ν.prod angular) (jointGap f)
  have hpre' : (ν.prod angular) (jointBefore f) = (ν.prod angular) (jointFirst f) := hpre
  rw [← hpre', ← hunion, measure_union hdisj (jointGap_measurable f)]

theorem radial_gap_positive (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    0 < (ν.prod angular) (jointGap f) ↔ 0 < ν {r | dx f < (r:ℝ)} := by
  have hm : Measurable (fun r : ℝ≥0 => (angular : Measure Sphere) (gapSection f r)) :=
    measurable_measure_prodMk_left (jointGap_measurable f)
  have hs : Function.support (fun r : ℝ≥0 => (angular : Measure Sphere) (gapSection f r)) =
      {r : ℝ≥0 | dx f < (r:ℝ)} := by
    ext r
    change ((angular : Measure Sphere) (gapSection f r) ≠ 0) ↔ dx f < (r:ℝ)
    exact (bot_lt_iff_ne_bot).symm.trans (gapSection_positive_iff f r r.property)
  rw [Measure.prod_apply (jointGap_measurable f)]
  change (0 < ∫⁻ r : ℝ≥0, (angular : Measure Sphere) (gapSection f r) ∂ν) ↔ _
  rw [lintegral_pos_iff_support hm, hs]

theorem radial_strict_iff (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν secondEvent < radialLaw f ν firstEvent ↔ 0 < ν {r | dx f < (r:ℝ)} := by
  letI := radialLaw_probability f ν
  rw [radial_gap_sum]
  constructor
  · intro h
    apply (radial_gap_positive f ν).1
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    simpa [hz] using h
  · intro h
    exact ENNReal.lt_add_right (measure_ne_top (radialLaw f ν) _)
      ((radial_gap_positive f ν).2 h).ne'

theorem radial_weak_order (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν secondEvent ≤ radialLaw f ν firstEvent := by
  rw [radial_gap_sum]
  exact le_add_right le_rfl

def wSquared (f : Bool) : ℝ := if f then 618/5 else 1010/9
def dw (f : Bool) : ℝ := Real.sqrt (wSquared f)

theorem wSquared_pos (f : Bool) : 0 < wSquared f := by cases f <;> norm_num [wSquared]
theorem dw_pos (f : Bool) : 0 < dw f := Real.sqrt_pos.2 (wSquared_pos f)
theorem dw_sq (f : Bool) : (dw f)^2 = wSquared f := Real.sq_sqrt (wSquared_pos f).le

def projection (f : Bool) : Five := if f then
  vector 0 0 (27/5) (-43/5) (-16*Real.sqrt 2/5)
  else vector 0 0 (55/9) (-71/9) (-32/9)

def multiplierOne (f : Bool) : ℝ := if f then 27/5 else 55/9
def multiplierTwo (f : Bool) : ℝ := if f then 16/5 else 16/9

theorem projection_norm (f : Bool) : ‖projection f‖ = dw f := by
  apply (sq_eq_sq₀ (norm_nonneg _) (dw_pos f).le).mp
  rw [dw_sq, EuclideanSpace.real_norm_sq_eq]
  cases f <;> simp [projection, vector, Fin.sum_univ_succ, wSquared]
  all_goals ring_nf
  all_goals norm_num [Real.sq_sqrt]

theorem projection_inner (f : Bool) (z : Five) :
    inner ℝ (projection f) z =
      multiplierOne f*((scale 1 f z) 2-(scale 1 f z) 3)+
      multiplierTwo f*(-(scale 1 f z) 3-2*(scale 1 f z) 4) := by
  cases f <;> simp [projection, vector, PiLp.inner_apply, Fin.sum_univ_succ,
    multiplierOne, multiplierTwo, scale, fifthScale] <;> ring

theorem projection_geometry (f : Bool) :
    0 < (scale 1 f (projection f)) 2 ∧
      (scale 1 f (projection f)) 2-(scale 1 f (projection f)) 3 = 14 ∧
      -(scale 1 f (projection f)) 3-2*(scale 1 f (projection f)) 4 = 15 ∧
      (projection f) 0 = 0 := by
  cases f
  · change (0:ℝ) < 1*(55/9) ∧ 1*(55/9)-1*(-71/9) = 14 ∧
      -(1*(-71/9))-2*(1*1*(-32/9)) = 15 ∧ (0:ℝ) = 0
    norm_num
  · change (0:ℝ) < 1*(27/5) ∧ 1*(27/5)-1*(-43/5) = 14 ∧
      -(1*(-43/5))-2*(1*(Real.sqrt 2/2)*(-16*Real.sqrt 2/5)) = 15 ∧ (0:ℝ) = 0
    norm_num
    ring_nf
    norm_num [Real.sq_sqrt]

theorem second_norm_lower (f : Bool) (z : Five) (hz : scale 1 f z ∈ secondEvent) :
    dw f < ‖z‖ := by
  have hdot : wSquared f < inner ℝ (projection f) z := by
    rw [projection_inner]
    rcases hz with ⟨h₁,h₂,h₃⟩
    cases f <;> simp [wSquared, multiplierOne, multiplierTwo] <;> linarith
  have hb := real_inner_le_norm (projection f) z
  rw [projection_norm] at hb
  have hs := dw_sq f
  have hp := dw_pos f
  nlinarith

theorem radius_extension (f : Bool) (r : ℝ) (z : Five) (hr : 0 < r)
    (hz : ‖z‖ < r) (hz0 : z 0 = 0) (he : scale 1 f z ∈ secondEvent) :
    ∃ w : Five, ‖w‖ = r ∧ scale 1 f w ∈ secondEvent := by
  have hs : ‖z‖^2 < r^2 := (sq_lt_sq₀ (norm_nonneg _) hr.le).2 hz
  let w := vector (Real.sqrt (r^2-‖z‖^2)) (z 1) (z 2) (z 3) (z 4)
  refine ⟨w, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) hr.le).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [w, vector, Fin.sum_univ_succ]
    simp
    rw [Real.sq_sqrt (by linarith : 0 ≤ r^2-‖z‖^2)]
    have hn := EuclideanSpace.real_norm_sq_eq z
    simp [Fin.sum_univ_succ, hz0] at hn
    linarith
  · rcases he with ⟨h₁,h₂,h₃⟩
    change (-3 < 1*z 2 ∧ 14 < 1*z 2-1*z 3 ∧ 15 < -(1*z 3)-2*(1*fifthScale f*z 4))
    exact ⟨h₁,h₂,h₃⟩

theorem second_on_sphere (f : Bool) (r : ℝ) (hr : dw f < r) :
    (secondSection f r).Nonempty := by
  have hd := dw_pos f
  have hrp : 0 < r := lt_trans hd hr
  let t := (r/dw f+1)/2
  have ht : 1 < t := by dsimp [t]; have h := (one_lt_div hd).2 hr; linarith
  have htn : 0 < t := by linarith
  have htr : t*dw f < r := by dsimp [t]; field_simp; nlinarith
  let z := t • projection f
  have hz : ‖z‖ < r := by simpa [z, norm_smul, abs_of_pos htn, projection_norm, Real.norm_eq_abs] using htr
  have hz0 : z 0 = 0 := by simp [z, (projection_geometry f).2.2.2]
  have he : scale 1 f z ∈ secondEvent := by
    rcases projection_geometry f with ⟨hc,h₁,h₂,h₀⟩
    rw [show z = t • projection f from rfl, map_smul]
    change (-3 < t*(scale 1 f (projection f)) 2 ∧
      14 < t*(scale 1 f (projection f)) 2-t*(scale 1 f (projection f)) 3 ∧
      15 < -(t*(scale 1 f (projection f)) 3)-2*(t*(scale 1 f (projection f)) 4))
    have hp := mul_pos htn hc
    refine ⟨by linarith, ?_, ?_⟩
    · nlinarith [congrArg (fun x : ℝ => t*x) h₁]
    · nlinarith [congrArg (fun x : ℝ => t*x) h₂]
  obtain ⟨w,hw,he⟩ := radius_extension f r z hrp hz hz0 he
  obtain ⟨u,hu⟩ := direction_of_norm f r hrp w hw
  exact ⟨u, by change scale r f u ∈ secondEvent; rwa [hu]⟩

theorem secondSection_positive_iff (f : Bool) (r : ℝ) (hr : 0 ≤ r) :
    0 < (angular : Measure Sphere) (secondSection f r) ↔ dw f < r := by
  constructor
  · intro h
    have hne : (secondSection f r).Nonempty := nonempty_of_measure_ne_zero h.ne'
    obtain ⟨u,hu⟩ := hne
    change scale r f (u:Five) ∈ secondEvent at hu
    rw [scale_radius] at hu
    have hn : ‖(u:Five)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    have hl := second_norm_lower f (r • (u:Five)) hu
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hn] using hl
  · intro h
    exact angular_open_positive
      (secondEvent_open.preimage ((scale r f).continuous_of_finiteDimensional.comp continuous_subtype_val))
      (second_on_sphere f r h)

theorem radial_second_positive_iff (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    0 < radialLaw f ν secondEvent ↔ 0 < ν {r | dw f < (r:ℝ)} := by
  have hm : Measurable (fun r : ℝ≥0 => (angular : Measure Sphere) (secondSection f r)) :=
    measurable_measure_prodMk_left (jointSecond_measurable f)
  have hs : Function.support (fun r : ℝ≥0 => (angular : Measure Sphere) (secondSection f r)) =
      {r : ℝ≥0 | dw f < (r:ℝ)} := by
    ext r
    change ((angular : Measure Sphere) (secondSection f r) ≠ 0) ↔ dw f < (r:ℝ)
    exact (bot_lt_iff_ne_bot).symm.trans (secondSection_positive_iff f r r.property)
  rw [radialLaw, Measure.map_apply (radialPoint_continuous f).measurable secondEvent_open.measurableSet]
  change 0 < (ν.prod angular) (jointSecond f) ↔ _
  rw [Measure.prod_apply (jointSecond_measurable f)]
  change (0 < ∫⁻ r : ℝ≥0, (angular : Measure Sphere) (secondSection f r) ∂ν) ↔ _
  rw [lintegral_pos_iff_support hm, hs]

theorem dx_lt_dw (f : Bool) : dx f < dw f := by
  have hk := k_pos f
  have hd := dw_pos f
  apply (div_lt_iff₀ hk).2
  have hsq : (19:ℝ)^2 < (dw f*k f)^2 := by
    rw [mul_pow, dw_sq, k_sq]
    cases f <;> norm_num [wSquared, fifthScale, div_pow, Real.sq_sqrt]
  nlinarith [mul_pos hd hk]

theorem radial_both_positive_iff (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    (0 < radialLaw f ν secondEvent ∧ radialLaw f ν secondEvent < radialLaw f ν firstEvent) ↔
      0 < ν {r | dw f < (r:ℝ)} := by
  constructor
  · exact fun h => (radial_second_positive_iff f ν).1 h.1
  · intro h
    refine ⟨(radial_second_positive_iff f ν).2 h, (radial_strict_iff f ν).2 ?_⟩
    exact lt_of_lt_of_le h (measure_mono (fun r hr => lt_trans (dx_lt_dw f) hr))

def pairFlip : Five →ₗ[ℝ] Five where
  toFun x := vector (x 0) (-x 3) (x 2) (-x 1) (-x 4)
  map_add' x y := by ext i; fin_cases i <;> simp [vector] <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [vector]

theorem pairFlip_norm (x : Five) : ‖pairFlip x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [pairFlip, vector, Fin.sum_univ_succ]
  ring

def pairIsometry : Five →ₗᵢ[ℝ] Five := {pairFlip with norm_map' := pairFlip_norm}
def pairRotation : Five ≃ₗᵢ[ℝ] Five := pairIsometry.toLinearIsometryEquiv rfl

theorem pair_scale (σ : ℝ) (f : Bool) (x : Five) :
    pairFlip (scale σ f x) = scale σ f (pairRotation x) := by
  ext i
  fin_cases i <;> simp [pairFlip, scale, pairRotation, pairIsometry, vector]

def upperEvent (a : ℝ) : Set Five := {x | a < x 1+2*x 4}
def oppositeEvent (a : ℝ) : Set Five := {x | a < -x 3-2*x 4}

theorem upperEvent_named_rival (x : Five) : x ∈ upperEvent 19 ↔ 20+x 0 < 1+x 0+x 1+2*x 4 := by
  change (19 < x 1+2*x 4) ↔ _
  constructor <;> intro h <;> linarith

theorem oppositeEvent_named_rival (x : Five) : x ∈ oppositeEvent 15 ↔ 18+x 2+x 3+2*x 4 < 3+x 2 := by
  change (15 < -x 3-2*x 4) ↔ _
  constructor <;> intro h <;> linarith

theorem upperEvent_open (a : ℝ) : IsOpen (upperEvent a) := isOpen_lt continuous_const (by fun_prop)

theorem flip_event (a : ℝ) : pairFlip ⁻¹' upperEvent a = oppositeEvent a := by
  ext x
  change (a < -x 3+2*(-x 4)) ↔ (a < -x 3-2*x 4)
  ring_nf

theorem pair_normalLaw (σ : ℝ) (f : Bool) : (normalLaw σ f).map pairFlip = normalLaw σ f := by
  unfold normalLaw
  rw [Measure.map_map pairFlip.continuous_of_finiteDimensional.measurable
    (scale σ f).continuous_of_finiteDimensional.measurable]
  have heq : pairFlip ∘ scale σ f = (scale σ f) ∘ pairRotation := by
    funext x
    exact pair_scale σ f x
  rw [heq, ← Measure.map_map (scale σ f).continuous_of_finiteDimensional.measurable
    pairRotation.continuous.measurable, stdGaussian_map pairRotation]

theorem pair_radialLaw (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    (radialLaw f ν).map pairFlip = radialLaw f ν := by
  let R := Prod.map (id : ℝ≥0 → ℝ≥0) (sphereRotation pairRotation)
  have hp : MeasurePreserving R (ν.prod angular) (ν.prod angular) :=
    (MeasurePreserving.id ν).prod ⟨(sphereRotation pairRotation).measurable, angular_invariant pairRotation⟩
  unfold radialLaw
  rw [Measure.map_map pairFlip.continuous_of_finiteDimensional.measurable (radialPoint_continuous f).measurable]
  have heq : pairFlip ∘ radialPoint f = radialPoint f ∘ R := by
    funext p
    exact pair_scale p.1 f p.2
  rw [heq, ← Measure.map_map (radialPoint_continuous f).measurable hp.measurable, hp.map_eq]

theorem opposite_mass (μ : Measure Five) (hμ : μ.map pairFlip = μ) (a : ℝ) :
    μ (oppositeEvent a) = μ (upperEvent a) := by
  have h := congrArg (fun ν : Measure Five => ν (upperEvent a)) hμ
  rwa [Measure.map_apply pairFlip.continuous_of_finiteDimensional.measurable (upperEvent_open a).measurableSet,
    flip_event] at h

theorem upper_strict (μ : Measure Five) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    μ (upperEvent 19) < μ (upperEvent 15) := by
  let G : Set Five := {x | 15 < x 1+2*x 4 ∧ x 1+2*x 4 < 19}
  have hlo : IsOpen {x : Five | x 1+2*x 4 < 19} := isOpen_lt (by fun_prop) continuous_const
  have ho : IsOpen G := (upperEvent_open 15).inter hlo
  have hne : G.Nonempty := by
    refine ⟨vector 0 17 0 0 0, ?_⟩
    change (15:ℝ) < 17+2*0 ∧ 17+2*0 < 19
    norm_num
  have hp := ho.measure_pos μ hne
  have hd : Disjoint (upperEvent 19) G := by
    rw [disjoint_left]
    exact fun x hx hg => (not_lt_of_ge hx.le) hg.2
  have hs : upperEvent 19 ∪ G ⊆ upperEvent 15 := by
    intro x hx
    rcases hx with hx|hx
    · change 19 < x 1+2*x 4 at hx
      change 15 < x 1+2*x 4
      linarith
    · exact hx.1
  calc
    μ (upperEvent 19) < μ (upperEvent 19)+μ G := ENNReal.lt_add_right (measure_ne_top μ _) hp.ne'
    _ = μ (upperEvent 19 ∪ G) := (measure_union hd ho.measurableSet).symm
    _ ≤ μ (upperEvent 15) := measure_mono hs

theorem normal_paired_all_scales (σ : ℝ) (hσ : 0 < σ) (f : Bool) :
    normalLaw σ f (upperEvent 19) < normalLaw σ f (oppositeEvent 15) := by
  letI := normalLaw_open σ f hσ
  letI := normalLaw_isProbability σ f
  rw [opposite_mass _ (pair_normalLaw σ f)]
  exact upper_strict _

def pairThreshold (f : Bool) : ℝ := 15/k f
def bandSection (f : Bool) (r : ℝ) : Set Sphere :=
  {u | scale r f u ∈ upperEvent 15} \ {u | scale r f u ∈ upperEvent 19}

theorem band_on_sphere (f : Bool) (r : ℝ) (hr : pairThreshold f < r) :
    ∃ u : Sphere, 15 < (scale r f u) 1+2*(scale r f u) 4 ∧
      (scale r f u) 1+2*(scale r f u) 4 < 19 := by
  have hk := k_pos f
  have hrp : 0 < r := lt_trans (div_pos (by norm_num) hk) hr
  have hkr : 15 < k f*r := by simpa [mul_comm] using (div_lt_iff₀ hk).1 hr
  obtain ⟨h,hlo,hhi⟩ := exists_between (lt_min (by norm_num : (15:ℝ) < 19) hkr)
  obtain ⟨z,hzr,hzl,hza,hze⟩ := level_witness f r h hrp (by linarith) (lt_of_lt_of_le hhi (min_le_right _ _))
  obtain ⟨u,hu⟩ := direction_of_norm f r hrp z hzr
  refine ⟨u, ?_⟩
  rw [hu]
  change 15 < L f z ∧ L f z < 19
  rw [hzl]
  exact ⟨hlo,lt_of_lt_of_le hhi (min_le_left _ _)⟩

theorem bandSection_positive_iff (f : Bool) (r : ℝ) (hr : 0 ≤ r) :
    0 < (angular : Measure Sphere) (bandSection f r) ↔ pairThreshold f < r := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := nonempty_of_measure_ne_zero h.ne'
    have hn : ‖(u:Five)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.property
    have hl : 15 < L f (r • (u:Five)) := by
      change 15 < (scale 1 f (r • (u:Five))) 1+2*(scale 1 f (r • (u:Five))) 4
      rw [← scale_radius]
      exact hu.1
    have hb := L_bound f (r • (u:Five))
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hn, mul_one] at hb
    apply (div_lt_iff₀ (k_pos f)).2
    nlinarith
  · intro h
    let G : Set Sphere := {u | 15 < (scale r f u) 1+2*(scale r f u) 4 ∧
      (scale r f u) 1+2*(scale r f u) 4 < 19}
    have ho : IsOpen G := by
      have hc := (scale r f).continuous_of_finiteDimensional.comp (continuous_subtype_val : Continuous (fun u : Sphere => (u:Five)))
      have hlo : IsOpen {u : Sphere | (scale r f u) 1+2*(scale r f u) 4 < 19} :=
        isOpen_lt (by fun_prop) continuous_const
      exact ((upperEvent_open 15).preimage hc).inter hlo
    have hp := angular_open_positive ho (band_on_sphere f r h)
    have hs : G ⊆ bandSection f r := by
      intro u hu
      exact ⟨hu.1,not_lt_of_ge hu.2.le⟩
    exact lt_of_lt_of_le hp (measure_mono hs)

def jointUpper (f : Bool) (a : ℝ) : Set (ℝ≥0 × Sphere) := radialPoint f ⁻¹' upperEvent a
def jointBand (f : Bool) : Set (ℝ≥0 × Sphere) := jointUpper f 15 \ jointUpper f 19

theorem jointUpper_measurable (f : Bool) (a : ℝ) : MeasurableSet (jointUpper f a) :=
  (radialPoint_continuous f).measurable (upperEvent_open a).measurableSet

theorem jointBand_measurable (f : Bool) : MeasurableSet (jointBand f) :=
  (jointUpper_measurable f 15).diff (jointUpper_measurable f 19)

theorem radial_band_sum (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν (upperEvent 15) = radialLaw f ν (upperEvent 19)+(ν.prod angular) (jointBand f) := by
  have hs : jointUpper f 19 ⊆ jointUpper f 15 := by
    intro p hp
    change 19 < (radialPoint f p) 1+2*(radialPoint f p) 4 at hp
    change 15 < (radialPoint f p) 1+2*(radialPoint f p) 4
    linarith
  have hu : jointUpper f 19 ∪ jointBand f = jointUpper f 15 := by
    ext p
    constructor
    · rintro (hp|hp)
      · exact hs hp
      · exact hp.1
    · intro hp
      by_cases hh : p ∈ jointUpper f 19
      · exact Or.inl hh
      · exact Or.inr ⟨hp,hh⟩
  have hd : Disjoint (jointUpper f 19) (jointBand f) := disjoint_sdiff_self_right
  unfold radialLaw
  rw [Measure.map_apply (radialPoint_continuous f).measurable (upperEvent_open 15).measurableSet,
    Measure.map_apply (radialPoint_continuous f).measurable (upperEvent_open 19).measurableSet]
  change (ν.prod angular) (jointUpper f 15) = (ν.prod angular) (jointUpper f 19)+(ν.prod angular) (jointBand f)
  rw [← hu,measure_union hd (jointBand_measurable f)]

theorem radial_band_positive (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    0 < (ν.prod angular) (jointBand f) ↔ 0 < ν {r | pairThreshold f < (r:ℝ)} := by
  have hm : Measurable (fun r : ℝ≥0 => (angular : Measure Sphere) (bandSection f r)) :=
    measurable_measure_prodMk_left (jointBand_measurable f)
  have hs : Function.support (fun r : ℝ≥0 => (angular : Measure Sphere) (bandSection f r)) =
      {r : ℝ≥0 | pairThreshold f < (r:ℝ)} := by
    ext r
    change ((angular : Measure Sphere) (bandSection f r) ≠ 0) ↔ pairThreshold f < (r:ℝ)
    exact (bot_lt_iff_ne_bot).symm.trans (bandSection_positive_iff f r r.property)
  rw [Measure.prod_apply (jointBand_measurable f)]
  change (0 < ∫⁻ r : ℝ≥0, (angular : Measure Sphere) (bandSection f r) ∂ν) ↔ _
  rw [lintegral_pos_iff_support hm,hs]

theorem radial_paired_strict_iff (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν (upperEvent 19) < radialLaw f ν (oppositeEvent 15) ↔
      0 < ν {r | pairThreshold f < (r:ℝ)} := by
  letI := radialLaw_probability f ν
  rw [opposite_mass _ (pair_radialLaw f ν),radial_band_sum]
  constructor
  · intro h
    apply (radial_band_positive f ν).1
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    simpa [hz] using h
  · intro h
    exact ENNReal.lt_add_right (measure_ne_top (radialLaw f ν) _)
      ((radial_band_positive f ν).2 h).ne'

theorem radial_paired_weak_order (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν (upperEvent 19) ≤ radialLaw f ν (oppositeEvent 15) := by
  rw [opposite_mass _ (pair_radialLaw f ν),radial_band_sum]
  exact le_add_right le_rfl

theorem exact_scale_and_cutoffs :
    fifthScale false = 1 ∧ fifthScale true = 1/Real.sqrt 2 ∧
    k false = Real.sqrt 5 ∧ k true = Real.sqrt 3 ∧
    dx false = 19/Real.sqrt 5 ∧ dx true = 19/Real.sqrt 3 ∧
    dw false = Real.sqrt (1010/9) ∧ dw true = Real.sqrt (618/5) := by
  have hf : fifthScale true = 1/Real.sqrt 2 := by
    dsimp [fifthScale]
    have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have ke : k false = Real.sqrt 5 := by
    apply (sq_eq_sq₀ (k_pos false).le (Real.sqrt_nonneg _)).mp
    rw [k_sq]
    norm_num [fifthScale]
  have kf : k true = Real.sqrt 3 := by
    apply (sq_eq_sq₀ (k_pos true).le (Real.sqrt_nonneg _)).mp
    rw [k_sq]
    norm_num [fifthScale,div_pow,Real.sq_sqrt]
  exact ⟨rfl,hf,ke,kf,by rw [dx,ke],by rw [dx,kf],rfl,rfl⟩

theorem proposition_normal (σ : ℝ) (hσ : 0 < σ) (f : Bool) :
    normalLaw σ f (upperEvent 19) < normalLaw σ f (oppositeEvent 15) ∧
      0 < normalLaw σ f secondEvent ∧ normalLaw σ f secondEvent < normalLaw σ f firstEvent :=
  ⟨normal_paired_all_scales σ hσ f,normal_reversal_all_scales σ hσ f⟩

theorem proposition_radial (f : Bool) (ν : Measure ℝ≥0) [IsProbabilityMeasure ν] :
    radialLaw f ν secondEvent ≤ radialLaw f ν firstEvent ∧
    (radialLaw f ν secondEvent < radialLaw f ν firstEvent ↔ 0 < ν {r | dx f < (r:ℝ)}) ∧
    ((0 < radialLaw f ν secondEvent ∧ radialLaw f ν secondEvent < radialLaw f ν firstEvent) ↔
      0 < ν {r | dw f < (r:ℝ)}) ∧
    radialLaw f ν (upperEvent 19) ≤ radialLaw f ν (oppositeEvent 15) ∧
    (radialLaw f ν (upperEvent 19) < radialLaw f ν (oppositeEvent 15) ↔
      0 < ν {r | pairThreshold f < (r:ℝ)}) :=
  ⟨radial_weak_order f ν,radial_strict_iff f ν,radial_both_positive_iff f ν,
    radial_paired_weak_order f ν,radial_paired_strict_iff f ν⟩



#print axioms MSRSelecaoNormal.fifthScale_pos
#print axioms MSRSelecaoNormal.scale_surjective
#print axioms MSRSelecaoNormal.gaussianReal_open
#print axioms MSRSelecaoNormal.stdGaussian_open
#print axioms MSRSelecaoNormal.normalLaw_open
#print axioms MSRSelecaoNormal.normalLaw_isProbability
#print axioms MSRSelecaoNormal.canonical_norm_sq
#print axioms MSRSelecaoNormal.rotation_gaussian
#print axioms MSRSelecaoNormal.transfer_scale
#print axioms MSRSelecaoNormal.transfer_normalLaw
#print axioms MSRSelecaoNormal.firstEvent_selection
#print axioms MSRSelecaoNormal.secondEvent_selection
#print axioms MSRSelecaoNormal.margin_pos
#print axioms MSRSelecaoNormal.firstEvent_open
#print axioms MSRSelecaoNormal.secondEvent_open
#print axioms MSRSelecaoNormal.gapEvent_open
#print axioms MSRSelecaoNormal.secondEvent_nonempty
#print axioms MSRSelecaoNormal.gapEvent_nonempty
#print axioms MSRSelecaoNormal.transfer_strong_inclusion
#print axioms MSRSelecaoNormal.transfer_surjective
#print axioms MSRSelecaoNormal.strict_comparison
#print axioms MSRSelecaoNormal.normal_reversal_all_scales
#print axioms MSRSelecaoNormal.normalLaw_independent_coordinates
#print axioms MSRSelecaoNormal.sector_rotation
#print axioms MSRSelecaoNormal.sphereRaw_invariant
#print axioms MSRSelecaoNormal.sphereFinite_nonzero
#print axioms MSRSelecaoNormal.angular_invariant
#print axioms MSRSelecaoNormal.angular_open_positive
#print axioms MSRSelecaoNormal.k_sq
#print axioms MSRSelecaoNormal.k_pos
#print axioms MSRSelecaoNormal.L_eq_inner
#print axioms MSRSelecaoNormal.L_bound
#print axioms MSRSelecaoNormal.level_witness
#print axioms MSRSelecaoNormal.direction_of_norm
#print axioms MSRSelecaoNormal.gap_on_sphere
#print axioms MSRSelecaoNormal.scale_radius
#print axioms MSRSelecaoNormal.firstSection_empty
#print axioms MSRSelecaoNormal.angular_preimage
#print axioms MSRSelecaoNormal.gapSection_measurable
#print axioms MSRSelecaoNormal.gapSection_positive_iff
#print axioms MSRSelecaoNormal.radialPoint_continuous
#print axioms MSRSelecaoNormal.productRotation_preserves
#print axioms MSRSelecaoNormal.radialLaw_invariant
#print axioms MSRSelecaoNormal.radialLaw_probability
#print axioms MSRSelecaoNormal.jointFirst_measurable
#print axioms MSRSelecaoNormal.jointSecond_measurable
#print axioms MSRSelecaoNormal.jointBefore_measurable
#print axioms MSRSelecaoNormal.jointGap_measurable
#print axioms MSRSelecaoNormal.jointSecond_subset
#print axioms MSRSelecaoNormal.radial_gap_sum
#print axioms MSRSelecaoNormal.radial_gap_positive
#print axioms MSRSelecaoNormal.radial_strict_iff
#print axioms MSRSelecaoNormal.radial_weak_order
#print axioms MSRSelecaoNormal.wSquared_pos
#print axioms MSRSelecaoNormal.dw_pos
#print axioms MSRSelecaoNormal.dw_sq
#print axioms MSRSelecaoNormal.projection_norm
#print axioms MSRSelecaoNormal.projection_inner
#print axioms MSRSelecaoNormal.projection_geometry
#print axioms MSRSelecaoNormal.second_norm_lower
#print axioms MSRSelecaoNormal.radius_extension
#print axioms MSRSelecaoNormal.second_on_sphere
#print axioms MSRSelecaoNormal.secondSection_positive_iff
#print axioms MSRSelecaoNormal.radial_second_positive_iff
#print axioms MSRSelecaoNormal.dx_lt_dw
#print axioms MSRSelecaoNormal.radial_both_positive_iff
#print axioms MSRSelecaoNormal.pairFlip_norm
#print axioms MSRSelecaoNormal.pair_scale
#print axioms MSRSelecaoNormal.upperEvent_named_rival
#print axioms MSRSelecaoNormal.oppositeEvent_named_rival
#print axioms MSRSelecaoNormal.upperEvent_open
#print axioms MSRSelecaoNormal.flip_event
#print axioms MSRSelecaoNormal.pair_normalLaw
#print axioms MSRSelecaoNormal.pair_radialLaw
#print axioms MSRSelecaoNormal.opposite_mass
#print axioms MSRSelecaoNormal.upper_strict
#print axioms MSRSelecaoNormal.normal_paired_all_scales
#print axioms MSRSelecaoNormal.band_on_sphere
#print axioms MSRSelecaoNormal.bandSection_positive_iff
#print axioms MSRSelecaoNormal.jointUpper_measurable
#print axioms MSRSelecaoNormal.jointBand_measurable
#print axioms MSRSelecaoNormal.radial_band_sum
#print axioms MSRSelecaoNormal.radial_band_positive
#print axioms MSRSelecaoNormal.radial_paired_strict_iff
#print axioms MSRSelecaoNormal.radial_paired_weak_order
#print axioms MSRSelecaoNormal.exact_scale_and_cutoffs
#print axioms MSRSelecaoNormal.proposition_normal
#print axioms MSRSelecaoNormal.proposition_radial

end
end MSRSelecaoNormal
