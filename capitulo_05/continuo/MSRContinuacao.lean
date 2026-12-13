import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace MSRContinuacao

noncomputable def equation (h m t r : ℝ) : ℝ := h / m * (1-r)^t * (1-r^t) - r^t

theorem equation_continuous (h m t : ℝ) (ht : 0 < t) :
    Continuous (equation h m t) := by
  have hc : Continuous (fun r : ℝ => r^t) := Real.continuous_rpow_const ht.le
  have hd : Continuous (fun r : ℝ => (1-r)^t) :=
    hc.comp (continuous_const.sub continuous_id)
  exact ((continuous_const.mul hd).mul (continuous_const.sub hc)).sub hc

theorem equation_strictAnti (h m t : ℝ) (hh : 0 < h) (hm : 0 < m)
    (ht : 0 < t) : StrictAntiOn (equation h m t) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hp : x^t < y^t := Real.rpow_lt_rpow hx.1 hxy ht
  have hy₁ : y^t ≤ 1 := by
    simpa using Real.rpow_le_rpow hy.1 hy.2 ht.le
  have ha : (1-y)^t ≤ (1-x)^t :=
    Real.rpow_le_rpow (sub_nonneg.mpr hy.2) (by linarith) ht.le
  have hb : 1-y^t ≤ 1-x^t := by linarith
  have hc : (1-y)^t * (1-y^t) ≤ (1-x)^t * (1-x^t) :=
    mul_le_mul ha hb (by linarith) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)
  have hd := mul_le_mul_of_nonneg_left hc (div_pos hh hm).le
  dsimp [equation]
  nlinarith

theorem unique_ratio (h m p : ℝ) (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ equation h m (p-1) r = 0 := by
  have ht : 0 < p-1 := by linarith
  have h0 : equation h m (p-1) 0 = h/m := by
    simp [equation, Real.zero_rpow (ne_of_gt ht)]
  have h1 : equation h m (p-1) 1 = -1 := by simp [equation]
  have hz : 0 ∈ Set.Icc (equation h m (p-1) 1) (equation h m (p-1) 0) := by
    rw [h0,h1]
    exact ⟨by norm_num, (div_pos hh hm).le⟩
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    (equation_continuous h m (p-1) ht).continuousOn hz
  have hr₀ : 0 < r := by
    by_contra hn
    have hzero : r=0 := le_antisymm (le_of_not_gt hn) hr.1
    rw [hzero,h0] at he
    exact (ne_of_gt (div_pos hh hm)) he
  have hr₁ : r < 1 := by
    by_contra hn
    have hone : r=1 := le_antisymm hr.2 (le_of_not_gt hn)
    rw [hone,h1] at he
    norm_num at he
  refine ⟨r,⟨hr₀,hr₁,he⟩,?_⟩
  intro s hs
  have hanti := equation_strictAnti h m (p-1) hh hm ht
  rcases lt_trichotomy s r with hlt | heq | hgt
  · have hh' := hanti ⟨hs.1.le,hs.2.1.le⟩ hr hlt
    rw [he,hs.2.2] at hh'
    exact False.elim (lt_irrefl _ hh')
  · exact heq
  · have hh' := hanti hr ⟨hs.1.le,hs.2.1.le⟩ hgt
    rw [he,hs.2.2] at hh'
    exact False.elim (lt_irrefl _ hh')

theorem equilibrium (h m t r : ℝ) (hm : m ≠ 0)
    (he : equation h m t r = 0) :
    (m+h*(1-r)^t)*r^t = h*(1-r)^t := by
  dsimp [equation] at he
  field_simp [hm] at he
  nlinarith

theorem power_tangent_lt (p x y : ℝ) (hp : 1 < p) (hx : 0 < x)
    (hy : 0 ≤ y) (hne : y ≠ x) :
    x^p + p*x^(p-1)*(y-x) < y^p := by
  have hc := strictConvexOn_rpow hp
  have hd : HasDerivAt (fun z : ℝ => z^p) (p*x^(p-1)) x := by
    simpa using (hasDerivAt_id x).rpow_const (Or.inl (ne_of_gt hx))
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · have hs := hc.slope_lt_of_hasDerivAt hy hx.le hyx hd
    have hb : (x^p-y^p)/(x-y) < p*x^(p-1) := by
      simpa only [slope_def_field] using hs
    have hh := (div_lt_iff₀ (sub_pos.mpr hyx)).mp hb
    nlinarith
  · have hs := hc.lt_slope_of_hasDerivAt hx.le hy hxy hd
    have hb : p*x^(p-1) < (y^p-x^p)/(y-x) := by
      simpa only [slope_def_field] using hs
    have hh := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hb
    nlinarith

theorem power_tangent_le (p x y : ℝ) (hp : 1 < p) (hx : 0 < x)
    (hy : 0 ≤ y) : x^p + p*x^(p-1)*(y-x) ≤ y^p := by
  by_cases he : y=x
  · subst y
    simp
  · exact (power_tangent_lt p x y hp hx hy he).le

theorem coefficient_value (h m p r : ℝ) (hm : m ≠ 0) (hr : 0 < r)
    (hr₁ : r < 1) (he : equation h m (p-1) r = 0) :
    h*(1-r)^p + (m+h*(1-r)^(p-1))*r^p = h*(1-r)^(p-1) := by
  have heq := equilibrium h m (p-1) r hm he
  have hrp : r^p = r^(p-1)*r := by
    have hz : p=(p-1)+1 := by ring
    conv_lhs => rw [hz]
    rw [Real.rpow_add hr]
    simp
  have hsp : (1-r)^p = (1-r)^(p-1)*(1-r) := by
    have hz : p=(p-1)+1 := by ring
    conv_lhs => rw [hz]
    rw [Real.rpow_add (sub_pos.mpr hr₁)]
    simp
  rw [hrp,hsp]
  nlinarith

theorem scaled_equilibrium (h m p r a : ℝ) (hm : m ≠ 0)
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 ≤ a)
    (he : equation h m (p-1) r = 0) :
    h*p*((1-r)*a)^(p-1) =
      (m+h*(1-r)^(p-1))*p*(r*a)^(p-1) := by
  rw [Real.mul_rpow (sub_nonneg.mpr hr₁.le) ha, Real.mul_rpow hr.le ha]
  have heq := equilibrium h m (p-1) r hm he
  calc
    _ = (h*(1-r)^(p-1))*p*a^(p-1) := by ring
    _ = ((m+h*(1-r)^(p-1))*r^(p-1))*p*a^(p-1) := by rw [heq]
    _ = _ := by ring

theorem one_step_strict (h m p r a b : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 < a) (hb : 0 ≤ b) (he : equation h m (p-1) r = 0)
    (hne : b ≠ r*a) :
    h*(1-r)^(p-1)*a^p <
      h*(max (a-b) 0)^p + (m+h*(1-r)^(p-1))*b^p := by
  let c := h*(1-r)^(p-1)
  have hc : 0 < c := mul_pos hh (Real.rpow_pos_of_pos (sub_pos.mpr hr₁) _)
  have hu₀ : 0 < (1-r)*a := mul_pos (sub_pos.mpr hr₁) ha
  have hv₀ : 0 < r*a := mul_pos hr ha
  have hu := power_tangent_le p ((1-r)*a) (max (a-b) 0) hp hu₀ (le_max_right _ _)
  have hv := power_tangent_lt p (r*a) b hp hv₀ hb hne
  have hU := mul_le_mul_of_nonneg_left hu hh.le
  have hV := mul_lt_mul_of_pos_left hv (show 0 < m+c by linarith)
  have hs := scaled_equilibrium h m p r a (ne_of_gt hm) hr hr₁ ha.le he
  have hvalue := coefficient_value h m p r (ne_of_gt hm) hr hr₁ he
  have hpu : ((1-r)*a)^p = (1-r)^p*a^p :=
    Real.mul_rpow (sub_nonneg.mpr hr₁.le) ha.le
  have hpv : (r*a)^p = r^p*a^p := Real.mul_rpow hr.le ha.le
  have hbase : h*((1-r)*a)^p + (m+c)*(r*a)^p = c*a^p := by
    rw [hpu,hpv]
    dsimp [c]
    nlinarith [congrArg (fun z : ℝ => z*a^p) hvalue]
  have hshift : h*p*((1-r)*a)^(p-1)*(max (a-b) 0-(1-r)*a) +
      (m+c)*p*(r*a)^(p-1)*(b-r*a) =
      (m+c)*p*(r*a)^(p-1)*(max (a-b) 0+b-a) := by
    dsimp [c] at hs ⊢
    nlinarith [congrArg (fun z : ℝ => z*(max (a-b) 0-(1-r)*a)) hs]
  have hpos : 0 ≤ (m+c)*p*(r*a)^(p-1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (Real.rpow_nonneg hv₀.le _)
  have hexcess : 0 ≤ max (a-b) 0+b-a := by
    have hx := le_max_left (a-b) 0
    linarith
  have hnonneg := mul_nonneg hpos hexcess
  change c*a^p < h*(max (a-b) 0)^p+(m+c)*b^p
  nlinarith

theorem one_step_value (h m p r a : ℝ) (hm : m ≠ 0) (hr : 0 < r)
    (hr₁ : r < 1) (ha : 0 ≤ a) (he : equation h m (p-1) r = 0) :
    h*(max (a-r*a) 0)^p + (m+h*(1-r)^(p-1))*(r*a)^p =
      h*(1-r)^(p-1)*a^p := by
  have hd : a-r*a = (1-r)*a := by ring
  rw [hd,max_eq_left (mul_nonneg (sub_nonneg.mpr hr₁.le) ha)]
  rw [Real.mul_rpow (sub_nonneg.mpr hr₁.le) ha,Real.mul_rpow hr.le ha]
  have hv := coefficient_value h m p r hm hr hr₁ he
  nlinarith [congrArg (fun z : ℝ => z*a^p) hv]

theorem one_step_lower (h m p r a b : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : equation h m (p-1) r = 0) :
    h*(1-r)^(p-1)*a^p ≤
      h*(max (a-b) 0)^p + (m+h*(1-r)^(p-1))*b^p := by
  by_cases hz : a=0
  · subst a
    have hpow : (0:ℝ)^p=0 := Real.zero_rpow (by linarith)
    have hc : 0 ≤ m+h*(1-r)^(p-1) :=
      add_nonneg hm.le (mul_nonneg hh.le (Real.rpow_nonneg (sub_nonneg.mpr hr₁.le) _))
    simpa [hpow,max_eq_right (show -b ≤ 0 by linarith)] using
      mul_nonneg hc (Real.rpow_nonneg hb p)
  · by_cases heq : b=r*a
    · subst b
      exact (one_step_value h m p r a (ne_of_gt hm) hr hr₁ ha he).ge
    · exact (one_step_strict h m p r a b hh hm hp hr hr₁
        (lt_of_le_of_ne ha (Ne.symm hz)) hb he heq).le

theorem one_step_eq_iff (h m p r a b : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 < a) (hb : 0 ≤ b) (he : equation h m (p-1) r = 0) :
    h*(max (a-b) 0)^p + (m+h*(1-r)^(p-1))*b^p =
      h*(1-r)^(p-1)*a^p ↔ b=r*a := by
  constructor
  · intro hv
    by_contra hn
    have hs := one_step_strict h m p r a b hh hm hp hr hr₁ ha hb he hn
    linarith
  · intro hv
    subst b
    exact one_step_value h m p r a (ne_of_gt hm) hr hr₁ ha.le he

noncomputable def step (h m p a b : ℝ) : ℝ := h*(max (a-b) 0)^p+m*b^p

theorem prefix_lower_bound (h m p r : ℝ) (x : ℕ → ℝ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0) (N : ℕ) :
    h*(1-r)^(p-1)*(x 0)^p ≤
      (∑ i ∈ Finset.range N, step h m p (x i) (x (i+1))) +
        h*(1-r)^(p-1)*(x N)^p := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hs := one_step_lower h m p r (x n) (x (n+1)) hh hm hp hr hr₁ (hx n) (hx (n+1)) he
    rw [Finset.sum_range_succ]
    dsimp [step] at ih ⊢
    nlinarith

theorem residual_identity (h m p c : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N,
      (step h m p (x i) (x (i+1)) + c*(x (i+1))^p - c*(x i)^p)) =
      (∑ i ∈ Finset.range N, step h m p (x i) (x (i+1))) + c*(x N)^p-c*(x 0)^p := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]
    ring

theorem infinite_lower_bound (h m p r : ℝ) (x : ℕ → ℝ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0)
    (hxsum : Summable (fun i => (x i)^p))
    (hesum : Summable (fun i => step h m p (x i) (x (i+1)))) :
    h*(1-r)^(p-1)*(x 0)^p ≤ ∑' i, step h m p (x i) (x (i+1)) := by
  have hc := hesum.hasSum.tendsto_sum_nat.add
    (hxsum.tendsto_atTop_zero.const_mul (h*(1-r)^(p-1)))
  have hle := ge_of_tendsto hc (Filter.Eventually.of_forall
    (fun N => prefix_lower_bound h m p r x hh hm hp hr hr₁ hx he N))
  simpa using hle

theorem one_step_eq_nonneg (h m p r a b : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : equation h m (p-1) r = 0) :
    step h m p a b + h*(1-r)^(p-1)*b^p = h*(1-r)^(p-1)*a^p ↔ b=r*a := by
  by_cases hz : a=0
  · subst a
    have h0 : (0:ℝ)^p=0 := Real.zero_rpow (by linarith)
    have hc : 0 < m+h*(1-r)^(p-1) :=
      add_pos_of_pos_of_nonneg hm (mul_nonneg hh.le (Real.rpow_nonneg (by linarith) _))
    have hn : max (-b) 0=0 := max_eq_right (by linarith)
    simp only [step,zero_sub,hn,h0,mul_zero,zero_add,mul_zero]
    constructor
    · intro hv
      have heq : (m+h*(1-r)^(p-1))*b^p=0 := by nlinarith
      have hpow := (mul_eq_zero.mp heq).resolve_left (ne_of_gt hc)
      by_contra hbn
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hbn)
      exact (ne_of_gt (Real.rpow_pos_of_pos hbpos p)) hpow
    · intro hv
      rw [hv,h0]
      ring
  · have hp' := one_step_eq_iff h m p r a b hh hm hp hr hr₁
      (lt_of_le_of_ne ha (Ne.symm hz)) hb he
    convert hp' using 1 <;> dsimp [step] <;> ring

theorem optimal_recurrence (h m p r : ℝ) (x : ℕ → ℝ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0)
    (hxsum : Summable (fun i => (x i)^p))
    (hesum : Summable (fun i => step h m p (x i) (x (i+1))))
    (hv : (∑' i, step h m p (x i) (x (i+1)))=h*(1-r)^(p-1)*(x 0)^p) :
    ∀ i, x (i+1)=r*x i := by
  let c := h*(1-r)^(p-1)
  let d := fun i => step h m p (x i) (x (i+1))+c*(x (i+1))^p-c*(x i)^p
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    have hs := one_step_lower h m p r (x i) (x (i+1)) hh hm hp hr hr₁ (hx i) (hx (i+1)) he
    dsimp [d,c,step]
    nlinarith
  have hlim : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, d i) Filter.atTop (nhds 0) := by
    have ht := (hesum.hasSum.tendsto_sum_nat.add
      (hxsum.tendsto_atTop_zero.const_mul c)).sub_const (c*(x 0)^p)
    simp only [hv,mul_zero,add_zero,sub_self] at ht
    simpa only [d,residual_identity,c,mul_zero,add_zero,sub_self] using ht
  intro i
  have hle : d i ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Filter.eventually_ge_atTop (i+1)] with N hN
    exact Finset.single_le_sum (fun j _ => hd j) (Finset.mem_range.mpr (by omega)))
  have hz := le_antisymm hle (hd i)
  apply (one_step_eq_nonneg h m p r (x i) (x (i+1)) hh hm hp hr hr₁ (hx i) (hx (i+1)) he).mp
  dsimp [d,c] at hz
  linarith

theorem geometric_power (a r p : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (i : ℕ) :
    (a*r^i)^p=a^p*(r^p)^i := by
  rw [Real.mul_rpow ha (pow_nonneg hr i)]
  have hri : (r^i)^p=(r^p)^i := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hr, mul_comm, Real.rpow_mul hr, Real.rpow_natCast]
  rw [hri]

theorem geometric_summable (a r p : ℝ) (ha : 0 ≤ a) (hr : 0 < r)
    (hr₁ : r < 1) (hp : 0 < p) : Summable (fun i : ℕ => (a*r^i)^p) := by
  have hpow : r^p < 1 := by
    simpa using Real.rpow_lt_rpow hr.le hr₁ hp
  have hs := (summable_geometric_of_lt_one (Real.rpow_nonneg hr.le p) hpow).mul_left (a^p)
  simpa only [geometric_power a r p ha hr.le] using hs

theorem geometric_attains (h m p r a : ℝ) (hm : 0 < m) (hp : 1 < p)
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 ≤ a) (he : equation h m (p-1) r=0) :
    Summable (fun i : ℕ => step h m p (a*r^i) (a*r^(i+1))) ∧
    (∑' i : ℕ, step h m p (a*r^i) (a*r^(i+1)))=h*(1-r)^(p-1)*a^p := by
  let c := h*(1-r)^(p-1)
  have hs := geometric_summable a r p ha hr hr₁ (by linarith)
  have ht := (geometric_summable (a*r) r p (mul_nonneg ha hr.le) hr hr₁ (by linarith))
  have heq : ∀ i : ℕ, step h m p (a*r^i) (a*r^(i+1)) =
      c*(a*r^i)^p-c*(a*r^(i+1))^p := by
    intro i
    have hv := one_step_value h m p r (a*r^i) (ne_of_gt hm) hr hr₁ (mul_nonneg ha (pow_nonneg hr.le i)) he
    have hre : r*(a*r^i)=a*r^(i+1) := by rw [pow_succ]; ring
    rw [hre] at hv
    dsimp [step,c]
    nlinarith
  have ht' : Summable (fun i : ℕ => (a*r^(i+1))^p) := by
    convert ht using 1
    ext i
    congr 1
    rw [pow_succ]
    ring
  have hen := (hs.mul_left c).sub (ht'.mul_left c)
  have hsum : Summable (fun i : ℕ => step h m p (a*r^i) (a*r^(i+1))) := by
    simpa only [heq] using hen
  refine ⟨hsum,?_⟩
  have hid : ∀ N, (∑ i ∈ Finset.range N, step h m p (a*r^i) (a*r^(i+1)))=
      c*a^p-c*(a*r^N)^p := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih,heq]; ring
  have hlim := (hsum.hasSum.tendsto_sum_nat)
  have hlim' : Filter.Tendsto (fun N => ∑ i ∈ Finset.range N,
      step h m p (a*r^i) (a*r^(i+1))) Filter.atTop (nhds (c*a^p)) := by
    simp only [hid]
    simpa using (tendsto_const_nhds.sub (hs.tendsto_atTop_zero.const_mul c))
  exact tendsto_nhds_unique hlim hlim'

theorem global_unique (h m p r : ℝ) (x : ℕ → ℝ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0)
    (hxsum : Summable (fun i => (x i)^p))
    (hesum : Summable (fun i => step h m p (x i) (x (i+1))))
    (hv : (∑' i, step h m p (x i) (x (i+1)))=h*(1-r)^(p-1)*(x 0)^p) :
    ∀ i, x i=x 0*r^i := by
  have hrec := optimal_recurrence h m p r x hh hm hp hr hr₁ hx he hxsum hesum hv
  intro i
  induction i with
  | zero => simp
  | succ n ih => rw [hrec,ih,pow_succ]; ring

theorem finite_recurrence (h m p r : ℝ) (x : ℕ → ℝ) (N : ℕ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0)
    (hv : (∑ i ∈ Finset.range N, step h m p (x i) (x (i+1))) +
      h*(1-r)^(p-1)*(x N)^p=h*(1-r)^(p-1)*(x 0)^p) :
    ∀ i < N, x (i+1)=r*x i := by
  let c := h*(1-r)^(p-1)
  let d := fun i => step h m p (x i) (x (i+1))+c*(x (i+1))^p-c*(x i)^p
  have hd : ∀ i, 0 ≤ d i := by
    intro i
    have hs := one_step_lower h m p r (x i) (x (i+1)) hh hm hp hr hr₁ (hx i) (hx (i+1)) he
    dsimp [d,c,step]
    nlinarith
  have hsum : (∑ i ∈ Finset.range N, d i)=0 := by
    dsimp [d]
    rw [residual_identity]
    dsimp [c]
    linarith
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp hsum
  intro i hi
  have hi' := hz i (Finset.mem_range.mpr hi)
  apply (one_step_eq_nonneg h m p r (x i) (x (i+1)) hh hm hp hr hr₁ (hx i) (hx (i+1)) he).mp
  dsimp [d,c] at hi'
  linarith

theorem finite_unique (h m p r : ℝ) (x : ℕ → ℝ) (N : ℕ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (hx : ∀ i, 0 ≤ x i) (he : equation h m (p-1) r = 0)
    (hv : (∑ i ∈ Finset.range N, step h m p (x i) (x (i+1))) +
      h*(1-r)^(p-1)*(x N)^p=h*(1-r)^(p-1)*(x 0)^p) :
    ∀ i ≤ N, x i=x 0*r^i := by
  have hrec := finite_recurrence h m p r x N hh hm hp hr hr₁ hx he hv
  intro i
  induction i with
  | zero => intro _; simp
  | succ n ih =>
    intro hi
    rw [hrec n (by omega),ih (by omega),pow_succ]
    ring

theorem finite_attains (h m p r a : ℝ) (N : ℕ) (hm : 0 < m)
    (hr : 0 < r) (hr₁ : r < 1) (ha : 0 ≤ a) (he : equation h m (p-1) r=0) :
    (∑ i ∈ Finset.range N, step h m p (a*r^i) (a*r^(i+1))) +
      h*(1-r)^(p-1)*(a*r^N)^p=h*(1-r)^(p-1)*a^p := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hv := one_step_value h m p r (a*r^n) (ne_of_gt hm) hr hr₁
      (mul_nonneg ha (pow_nonneg hr.le n)) he
    have hre : r*(a*r^n)=a*r^(n+1) := by rw [pow_succ]; ring
    rw [hre] at hv
    rw [Finset.sum_range_succ]
    dsimp [step] at ih ⊢
    nlinarith

theorem terminal_coefficient (h m p r a τ : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1) (ha : 0 < a)
    (he : equation h m (p-1) r=0)
    (hopt : ∀ b : ℝ, 0 ≤ b →
      h*(max (a-r*a) 0)^p+(m+τ)*(r*a)^p ≤ h*(max (a-b) 0)^p+(m+τ)*b^p) :
    τ=h*(1-r)^(p-1) := by
  have hb : 0 < r*a := mul_pos hr ha
  have hba : r*a < a := by nlinarith
  have hd₁ : HasDerivAt (fun b : ℝ => (a-b)^p)
      (-p*(a-r*a)^(p-1)) (r*a) := by
    simpa using ((hasDerivAt_const (r*a) a).sub (hasDerivAt_id (r*a))).rpow_const
      (Or.inl (ne_of_gt (sub_pos.mpr hba)))
  have hd₂ : HasDerivAt (fun b : ℝ => b^p) (p*(r*a)^(p-1)) (r*a) := by
    simpa using (hasDerivAt_id (r*a)).rpow_const (Or.inl (ne_of_gt hb))
  have hmin : IsLocalMin (fun b : ℝ => h*(a-b)^p+(m+τ)*b^p) (r*a) := by
    change ∀ᶠ b in nhds (r*a), h*(a-r*a)^p+(m+τ)*(r*a)^p ≤ h*(a-b)^p+(m+τ)*b^p
    filter_upwards [eventually_lt_nhds hba,eventually_gt_nhds hb] with b hbl hbg
    simpa only [max_eq_left (sub_nonneg.mpr hba.le),max_eq_left (sub_nonneg.mpr hbl.le)] using hopt b hbg.le
  have hder := hmin.hasDerivAt_eq_zero ((hd₁.const_mul h).add (hd₂.const_mul (m+τ)))
  have hs := scaled_equilibrium h m p r a (ne_of_gt hm) hr hr₁ ha.le he
  have heq : a-r*a=(1-r)*a := by ring
  rw [heq] at hder
  have hprod : (τ-h*(1-r)^(p-1))*(p*(r*a)^(p-1))=0 := by nlinarith
  have hpos : 0 < p*(r*a)^(p-1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hb _)
  have hz := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hpos)
  linarith

theorem finite_terminal_necessity (h m p r τ : ℝ) (x : ℕ → ℝ) (k : ℕ)
    (hh : 0 < h) (hm : 0 < m) (hp : 1 < p) (hr : 0 < r) (hr₁ : r < 1)
    (ha : 0 < x k) (he : equation h m (p-1) r=0) (hgeo : x (k+1)=r*x k)
    (hopt : ∀ b : ℝ, 0 ≤ b →
      (∑ i ∈ Finset.range (k+1), step h m p (x i) (x (i+1))) + τ*(x (k+1))^p ≤
      (∑ i ∈ Finset.range (k+1), step h m p
        ((Function.update x (k+1) b) i) ((Function.update x (k+1) b) (i+1))) + τ*b^p) :
    τ=h*(1-r)^(p-1) := by
  apply terminal_coefficient h m p r (x k) τ hh hm hp hr hr₁ ha he
  intro b hb
  have hsum : (∑ i ∈ Finset.range k, step h m p
      ((Function.update x (k+1) b) i) ((Function.update x (k+1) b) (i+1))) =
      ∑ i ∈ Finset.range k, step h m p (x i) (x (i+1)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hil : i < k := Finset.mem_range.mp hi
    rw [Function.update_of_ne (by omega : i ≠ k+1),
      Function.update_of_ne (by omega : i+1 ≠ k+1)]
  have hv := hopt b hb
  rw [Finset.sum_range_succ,Finset.sum_range_succ,hsum,
    Function.update_of_ne (by omega : k ≠ k+1),Function.update_self,hgeo] at hv
  dsimp [step] at hv
  nlinarith

#print axioms equation_continuous
#print axioms equation_strictAnti
#print axioms unique_ratio
#print axioms equilibrium
#print axioms power_tangent_lt
#print axioms power_tangent_le
#print axioms coefficient_value
#print axioms scaled_equilibrium
#print axioms one_step_strict
#print axioms one_step_value
#print axioms one_step_lower
#print axioms one_step_eq_iff
#print axioms prefix_lower_bound
#print axioms residual_identity
#print axioms infinite_lower_bound

#print axioms one_step_eq_nonneg
#print axioms optimal_recurrence
#print axioms geometric_power
#print axioms geometric_summable
#print axioms geometric_attains
#print axioms global_unique

#print axioms finite_recurrence
#print axioms finite_unique
#print axioms finite_attains
#print axioms terminal_coefficient

#print axioms finite_terminal_necessity

end MSRContinuacao
