import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MSRCertificados

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Quadratic (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (ell : V →ₗ[ℝ] ℝ)
    (k : ℝ) (u : V) : ℝ := b u u - 2 * ell u + k

theorem complete_square (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ell : V →ₗ[ℝ] ℝ) (k : ℝ) (center : V)
    (hsym : ∀ u v, b u v = b v u)
    (hcenter : ∀ v, b v center = ell v) (u : V) :
    Quadratic b ell k u = b (u - center) (u - center) + k - ell center := by
  unfold Quadratic
  simp only [map_sub, LinearMap.sub_apply]
  rw [hsym center u, hcenter u, hcenter center]
  ring

theorem quadratic_global_lower_bound (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ell : V →ₗ[ℝ] ℝ) (k : ℝ) (center : V)
    (hsym : ∀ u v, b u v = b v u)
    (hcenter : ∀ v, b v center = ell v)
    (hpos : ∀ v, 0 ≤ b v v) (u : V) :
    k - ell center ≤ Quadratic b ell k u := by
  rw [complete_square b ell k center hsym hcenter u]
  have := hpos (u - center)
  linarith

theorem quadratic_minimum_attained (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ell : V →ₗ[ℝ] ℝ) (k : ℝ) (center : V)
    (hsym : ∀ u v, b u v = b v u)
    (hcenter : ∀ v, b v center = ell v)
    (hpos : ∀ v, 0 ≤ b v v) :
    Quadratic b ell k center = k - ell center ∧
      ∀ u, Quadratic b ell k center ≤ Quadratic b ell k u := by
  have heq : Quadratic b ell k center = k - ell center := by
    rw [complete_square b ell k center hsym hcenter center]
    simp
  refine ⟨heq, ?_⟩
  intro u
  rw [heq]
  exact quadratic_global_lower_bound b ell k center hsym hcenter hpos u

theorem quadratic_minimizer_unique (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ell : V →ₗ[ℝ] ℝ) (k : ℝ) (center : V)
    (hsym : ∀ u v, b u v = b v u)
    (hcenter : ∀ v, b v center = ell v)
    (hstrict : ∀ v, v ≠ 0 → 0 < b v v) {u : V}
    (hmin : Quadratic b ell k u ≤ Quadratic b ell k center) : u = center := by
  by_contra hne
  have hv : u - center ≠ 0 := sub_ne_zero.mpr hne
  have hpositive := hstrict (u - center) hv
  rw [complete_square b ell k center hsym hcenter u,
    complete_square b ell k center hsym hcenter center] at hmin
  simp only [sub_self, map_zero] at hmin
  linarith

theorem quadratic_strict_constraint_impossible (b : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (ell : V →ₗ[ℝ] ℝ) (k threshold : ℝ) (center : V)
    (hsym : ∀ u v, b u v = b v u)
    (hcenter : ∀ v, b v center = ell v)
    (hpos : ∀ v, 0 ≤ b v v) (hcertificate : threshold ≤ k - ell center) :
    ¬ ∃ u, Quadratic b ell k u < threshold := by
  rintro ⟨u, hu⟩
  have hlower := quadratic_global_lower_bound b ell k center hsym hcenter hpos u
  linarith

theorem weighted_infeasibility {C U : Type*} [Fintype C]
    (loss : C → U → ℝ) (threshold weight : C → ℝ)
    (hw : ∀ c, 0 ≤ weight c)
    (hcertificate : ∀ u, 0 < ∑ c, weight c * (loss c u - threshold c)) :
    ¬ ∃ u, ∀ c, loss c u ≤ threshold c := by
  rintro ⟨u, hu⟩
  have hnonpos : (∑ c, weight c * (loss c u - threshold c)) ≤ 0 := by
    exact Finset.sum_nonpos (fun c _ => mul_nonpos_of_nonneg_of_nonpos (hw c) (sub_nonpos.mpr (hu c)))
  exact not_le_of_gt (hcertificate u) hnonpos

theorem single_obligation_infeasible {C U : Type*}
    (loss : C → U → ℝ) (threshold : C → ℝ) (c : C)
    (hcertificate : ∀ u, threshold c < loss c u) :
    ¬ ∃ u, ∀ j, loss j u ≤ threshold j := by
  rintro ⟨u, hu⟩
  exact not_le_of_gt (hcertificate u) (hu c)

theorem no_conflict_required {C U : Type*}
    (feasible : C → U → Prop) (c : C)
    (h : ¬ ∃ u, feasible c u) : ¬ ∃ u, ∀ j, feasible j u := by
  rintro ⟨u, hu⟩
  exact h ⟨u, hu c⟩

#print axioms complete_square
#print axioms quadratic_global_lower_bound
#print axioms quadratic_minimum_attained
#print axioms quadratic_minimizer_unique
#print axioms quadratic_strict_constraint_impossible
#print axioms weighted_infeasibility
#print axioms single_obligation_infeasible
#print axioms no_conflict_required

end MSRCertificados
