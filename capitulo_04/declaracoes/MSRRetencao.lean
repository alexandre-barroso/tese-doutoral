import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace MSRRetencao

inductive Truth where
  | yes
  | no
  | unknown
  deriving DecidableEq

def neg : Truth → Truth
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def conj : Truth → Truth → Truth
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def disj : Truth → Truth → Truth
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

noncomputable section

def bit (b : Bool) : ℝ := if b then 1 else 0

def active : Truth → ℝ
  | .yes => 1
  | _ => 0

def defined : Truth → ℝ
  | .unknown => 0
  | _ => 1

def pressure (t : Truth) : ℝ := defined t * (1 - active t)

theorem pressure_eq_indicator (t : Truth) :
    pressure t = if t = .no then 1 else 0 := by
  cases t <;> norm_num [pressure, defined, active] <;> decide

theorem pressure_zero_iff (t : Truth) : pressure t = 0 ↔ t ≠ .no := by
  cases t <;> norm_num [pressure, defined, active] <;> decide

theorem pressure_one_iff (t : Truth) : pressure t = 1 ↔ t = .no := by
  cases t <;> norm_num [pressure, defined, active] <;> decide

theorem neg_involution (t : Truth) : neg (neg t) = t := by
  cases t <;> rfl

theorem deMorgan_conj (s t : Truth) : neg (conj s t) = disj (neg s) (neg t) := by
  cases s <;> cases t <;> rfl

theorem deMorgan_disj (s t : Truth) : neg (disj s t) = conj (neg s) (neg t) := by
  cases s <;> cases t <;> rfl

theorem missing_subject_zero (missing : Prop) (t : Truth)
    (hstrict : missing → t ≠ .no) (hm : missing) : pressure t = 0 :=
  (pressure_zero_iff t).mpr (hstrict hm)

theorem missing_definition_unknown (missing : Prop) (t : Truth)
    (hstrict : missing → t = .unknown) (hm : missing) :
    t = .unknown ∧ defined t = 0 ∧ pressure t = 0 := by
  rw [hstrict hm]
  norm_num [defined, pressure, active]

theorem definition_strict_implies_subject_strict (missing : Prop) (t : Truth)
    (hstrict : missing → t = .unknown) : missing → t ≠ .no := by
  intro hm
  rw [hstrict hm]
  decide

theorem zero_pressure_not_definition :
    pressure (disj .unknown .yes) = 0 ∧ defined (disj .unknown .yes) = 1 := by
  norm_num [disj, pressure, defined, active]

def contribution (w lam : ℝ) (old : Bool) (act cons : Truth) : ℝ :=
  w * (bit old * pressure cons + lam * (1 - bit old) * active act * pressure cons)

def current (w : ℝ) (act cons : Truth) : ℝ :=
  w * active act * pressure cons

def residual (w : ℝ) (old : Bool) (act cons : Truth) : ℝ :=
  w * bit old * (1 - active act) * pressure cons

theorem old_contribution (w lam : ℝ) (act cons : Truth) :
    contribution w lam true act cons = w * pressure cons := by
  simp [contribution, bit]

theorem new_contribution (w lam : ℝ) (act cons : Truth) :
    contribution w lam false act cons = lam * current w act cons := by
  simp [contribution, bit, current]
  ring

theorem no_pressure_no_cost (w lam : ℝ) (old : Bool) (act cons : Truth)
    (hp : pressure cons = 0) : contribution w lam old act cons = 0 := by
  simp [contribution, hp]

theorem contribution_nonneg (w lam : ℝ) (old : Bool) (act cons : Truth)
    (hw : 0 ≤ w) (hlam : 0 ≤ lam) : 0 ≤ contribution w lam old act cons := by
  cases old <;> cases act <;> cases cons <;>
    simp_all [contribution, bit, pressure, defined, active]
  all_goals positivity

theorem lambda_one_split (w : ℝ) (old : Bool) (act cons : Truth) :
    contribution w 1 old act cons = current w act cons + residual w old act cons := by
  unfold contribution current residual
  ring

theorem lambda_zero (w : ℝ) (old : Bool) (act cons : Truth) :
    contribution w 0 old act cons = w * bit old * pressure cons := by
  simp [contribution]
  ring

theorem residual_nonneg (w : ℝ) (old : Bool) (act cons : Truth)
    (hw : 0 ≤ w) : 0 ≤ residual w old act cons := by
  cases old <;> cases act <;> cases cons <;>
    simp_all [residual, bit, pressure, defined, active]

theorem key_membership_preserved {K L : Type*} (h : K → L)
    (hinj : Function.Injective h) (A : Set K) (x : K) :
    h x ∈ h '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨y, hy, heq⟩
    have hxy : y = x := hinj heq
    simpa only [hxy] using hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem subject_equals_locus {I K : Type*} (key : I → K)
    (hinj : Function.Injective key) (marked : Set I) (i : I) :
    key i ∈ key '' marked ↔ i ∈ marked :=
  key_membership_preserved key hinj marked i

structure Locus where
  old : Bool
  activation : Truth
  consequence : Truth

def locusCost (w lam : ℝ) (l : Locus) : ℝ :=
  contribution w lam l.old l.activation l.consequence

theorem sum_loci_transport {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (w : I → ℝ) (w' : J → ℝ) (l : I → Locus) (l' : J → Locus)
    (hw : ∀ i, w' (e i) = w i) (hl : ∀ i, l' (e i) = l i) (lam : ℝ) :
    (∑ i, locusCost (w i) lam (l i)) = ∑ j, locusCost (w' j) lam (l' j) := by
  apply Fintype.sum_equiv e
  intro i
  rw [hw i, hl i]

theorem total_transport {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (w : I → ℝ) (w' : J → ℝ) (l : I → Locus) (l' : J → Locus)
    (hw : ∀ i, w' (e i) = w i) (hl : ∀ i, l' (e i) = l i)
    (F F' lam : ℝ) (hF : F' = F) :
    F + (∑ i, locusCost (w i) lam (l i)) = F' + ∑ j, locusCost (w' j) lam (l' j) := by
  rw [hF, sum_loci_transport e w w' l l' hw hl lam]

theorem lambda_one_total_eq_iff {I : Type*} [Fintype I]
    (w : I → ℝ) (l : I → Locus) (F : ℝ) (hw : ∀ i, 0 ≤ w i) :
    (F + (∑ i, locusCost (w i) 1 (l i)) =
        F + ∑ i, current (w i) (l i).activation (l i).consequence) ↔
      ∀ i, residual (w i) (l i).old (l i).activation (l i).consequence = 0 := by
  have hsplit : (∑ i, locusCost (w i) 1 (l i)) =
      (∑ i, current (w i) (l i).activation (l i).consequence) +
      ∑ i, residual (w i) (l i).old (l i).activation (l i).consequence := by
    simp only [locusCost, lambda_one_split, Finset.sum_add_distrib]
  rw [hsplit, add_right_inj, add_eq_left]
  simpa only [Finset.mem_univ, forall_const] using
    (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ)
      (f := fun i => residual (w i) (l i).old (l i).activation (l i).consequence)
      (fun i _ => residual_nonneg _ _ _ _ (hw i)))

def SameReadings (s t : Locus) : Prop :=
  s.old = t.old ∧ active s.activation = active t.activation ∧
    pressure s.consequence = pressure t.consequence

theorem locusCost_same_readings (w lam : ℝ) (s t : Locus)
    (h : SameReadings s t) : locusCost w lam s = locusCost w lam t := by
  rcases h with ⟨ha, hc, hp⟩
  unfold locusCost contribution
  rw [ha, hc, hp]

theorem sum_readings_transport {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (w : I → ℝ) (w' : J → ℝ) (l : I → Locus) (l' : J → Locus)
    (hw : ∀ i, w i = w' (e i)) (hl : ∀ i, SameReadings (l i) (l' (e i))) (lam : ℝ) :
    (∑ i, locusCost (w i) lam (l i)) = ∑ j, locusCost (w' j) lam (l' j) := by
  apply Fintype.sum_equiv e
  intro i
  rw [hw i]
  exact locusCost_same_readings _ _ _ _ (hl i)

def Score {X I : Type*} [Fintype I]
    (w : I → ℝ) (faith : X → ℝ) (l : X → I → Locus) (lam : ℝ) (x : X) : ℝ :=
  faith x + ∑ i, locusCost (w i) lam (l x i)

theorem candidate_cost_transport {X Y I J : Type*} [Fintype I] [Fintype J]
    (phi : X → Y) (e : X → I ≃ J) (w : I → ℝ) (w' : J → ℝ)
    (faith : X → ℝ) (faith' : Y → ℝ) (l : X → I → Locus) (l' : Y → J → Locus)
    (hw : ∀ x i, w i = w' (e x i))
    (hl : ∀ x i, SameReadings (l x i) (l' (phi x) (e x i)))
    (hf : ∀ x, faith x = faith' (phi x)) (lam : ℝ) (x : X) :
    Score w faith l lam x = Score w' faith' l' lam (phi x) := by
  unfold Score
  rw [hf x, sum_readings_transport (e x) w w' (l x) (l' (phi x)) (hw x) (hl x) lam]

theorem candidate_minima_transport {X Y I J : Type*} [Fintype I] [Fintype J]
    (phi : X ≃ Y) (e : X → I ≃ J) (w : I → ℝ) (w' : J → ℝ)
    (faith : X → ℝ) (faith' : Y → ℝ) (l : X → I → Locus) (l' : Y → J → Locus)
    (hw : ∀ x i, w i = w' (e x i))
    (hl : ∀ x i, SameReadings (l x i) (l' (phi x) (e x i)))
    (hf : ∀ x, faith x = faith' (phi x)) (lam : ℝ) (x : X) :
    (∀ z, Score w faith l lam x ≤ Score w faith l lam z) ↔
      ∀ z, Score w' faith' l' lam (phi x) ≤ Score w' faith' l' lam z := by
  have hs := candidate_cost_transport phi e w w' faith faith' l l' hw hl hf lam
  constructor
  · intro h y
    obtain ⟨z, rfl⟩ := phi.surjective y
    rw [← hs x, ← hs z]
    exact h z
  · intro h z
    rw [hs x, hs z]
    exact h (phi z)

#print axioms pressure_eq_indicator
#print axioms pressure_zero_iff
#print axioms pressure_one_iff
#print axioms neg_involution
#print axioms deMorgan_conj
#print axioms deMorgan_disj
#print axioms missing_subject_zero
#print axioms missing_definition_unknown
#print axioms definition_strict_implies_subject_strict
#print axioms zero_pressure_not_definition
#print axioms old_contribution
#print axioms new_contribution
#print axioms no_pressure_no_cost
#print axioms contribution_nonneg
#print axioms lambda_one_split
#print axioms lambda_zero
#print axioms residual_nonneg
#print axioms key_membership_preserved
#print axioms subject_equals_locus
#print axioms sum_loci_transport
#print axioms total_transport
#print axioms lambda_one_total_eq_iff
#print axioms locusCost_same_readings
#print axioms sum_readings_transport
#print axioms candidate_cost_transport
#print axioms candidate_minima_transport

end
end MSRRetencao
