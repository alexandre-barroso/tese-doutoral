import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

namespace MSRProbabilidadeFinita

variable {I O : Type*} [Fintype I] [Fintype O]

def Total (mass : I → ℝ) : ℝ := ∑ i, mass i

noncomputable def Normalized (mass : I → ℝ) (i : I) : ℝ := mass i / Total mass

def FiberMass [DecidableEq O] (observe : I → O) (mass : I → ℝ) (o : O) : ℝ :=
  ∑ i, if observe i = o then mass i else 0

theorem total_positive [Nonempty I] (mass : I → ℝ) (hm : ∀ i, 0 < mass i) :
    0 < Total mass := by
  classical
  exact Finset.sum_pos (fun i _ => hm i) Finset.univ_nonempty

theorem total_scaled (mass : I → ℝ) (c : ℝ) :
    Total (fun i => c * mass i) = c * Total mass := by
  simp only [Total, Finset.mul_sum]

theorem normalized_scaled (mass : I → ℝ) (c : ℝ) (hc : c ≠ 0) (i : I) :
    Normalized (fun j => c * mass j) i = Normalized mass i := by
  unfold Normalized
  rw [total_scaled]
  by_cases ht : Total mass = 0
  · simp [ht]
  · field_simp [hc, ht]

theorem normalization_iff_proportional (mass other : I → ℝ)
    (ht : Total mass ≠ 0) (ho : Total other ≠ 0) :
    (∀ i, Normalized other i = Normalized mass i) ↔
      ∃ c : ℝ, c ≠ 0 ∧ ∀ i, other i = c * mass i := by
  constructor
  · intro h
    refine ⟨Total other / Total mass, div_ne_zero ho ht, ?_⟩
    intro i
    have hi := h i
    unfold Normalized at hi
    have hcross := (div_eq_div_iff ho ht).mp hi
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff ht).mpr
    simpa only [mul_comm] using hcross
  · rintro ⟨c, hc, heq⟩ i
    have hfun : other = fun j => c * mass j := funext heq
    rw [hfun]
    exact normalized_scaled mass c hc i

theorem total_fiber_mass [DecidableEq O] (observe : I → O) (mass : I → ℝ) :
    Total (FiberMass observe mass) = Total mass := by
  classical
  unfold Total FiberMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

theorem normalized_fiber [DecidableEq O] (observe : I → O) (mass : I → ℝ) (o : O) :
    Normalized (FiberMass observe mass) o =
      ∑ i, if observe i = o then Normalized mass i else 0 := by
  classical
  unfold Normalized
  rw [total_fiber_mass]
  unfold FiberMass
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [div_eq_mul_inv]

noncomputable def ExponentialMass (base cost : I → ℝ) (temperature : ℝ) (i : I) : ℝ :=
  base i * Real.exp (-cost i / temperature)

omit [Fintype I] in
theorem common_cost_shift (base cost : I → ℝ) (temperature shift : ℝ) (i : I) :
    ExponentialMass base (fun j => cost j + shift) temperature i =
      Real.exp (-shift / temperature) * ExponentialMass base cost temperature i := by
  unfold ExponentialMass
  have hsplit : -(cost i + shift) / temperature =
      -shift / temperature + -cost i / temperature := by ring
  rw [hsplit, Real.exp_add]
  ring

theorem normalized_cost_shift (base cost : I → ℝ) (temperature shift : ℝ) (i : I) :
    Normalized (ExponentialMass base (fun j => cost j + shift) temperature) i =
      Normalized (ExponentialMass base cost temperature) i := by
  have hfun := funext (common_cost_shift base cost temperature shift)
  rw [hfun]
  exact normalized_scaled _ _ (Real.exp_ne_zero _) i

theorem deleting_losing_mass_identity (m1 m2 outside : ℝ)
    (hfirst : outside + m1 + m2 ≠ 0) (hsecond : outside + m1 ≠ 0) :
    (m1 + m2) / (outside + m1 + m2) - m1 / (outside + m1) =
      m2 * outside / ((outside + m1 + m2) * (outside + m1)) := by
  field_simp [hfirst, hsecond]
  ring

theorem deleting_losing_mass_decreases (m1 m2 outside : ℝ)
    (h1 : 0 < m1) (h2 : 0 < m2) (ho : 0 < outside) :
    m1 / (outside + m1) < (m1 + m2) / (outside + m1 + m2) := by
  have ha : 0 < outside + m1 + m2 := by positivity
  have hb : 0 < outside + m1 := by positivity
  have hid := deleting_losing_mass_identity m1 m2 outside ha.ne' hb.ne'
  have hpositive : 0 < m2 * outside / ((outside + m1 + m2) * (outside + m1)) := by positivity
  linarith

theorem same_mass_line_merges (base1 base2 cost temperature : ℝ) :
    base1 * Real.exp (-cost / temperature) + base2 * Real.exp (-cost / temperature) =
      (base1 + base2) * Real.exp (-cost / temperature) := by ring

#print axioms total_positive
#print axioms total_scaled
#print axioms normalized_scaled
#print axioms normalization_iff_proportional
#print axioms total_fiber_mass
#print axioms normalized_fiber
#print axioms common_cost_shift
#print axioms normalized_cost_shift
#print axioms deleting_losing_mass_identity
#print axioms deleting_losing_mass_decreases
#print axioms same_mass_line_merges

end MSRProbabilidadeFinita
