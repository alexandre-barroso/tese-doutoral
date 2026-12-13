import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Insert
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace MSRHerancaSaturacao

def SomeMarked {O : Type*} (origins marked : Set O) : Prop :=
  (origins ∩ marked).Nonempty

def AllMarked {O : Type*} (origins marked : Set O) : Prop :=
  origins.Nonempty ∧ origins ⊆ marked

def OneMarked {O : Type*} (origins marked : Set O) : Prop :=
  ∃ u ∈ marked, origins = {u}

theorem some_empty {O : Type*} (marked : Set O) : ¬ SomeMarked ∅ marked := by
  simp [SomeMarked]

theorem all_empty {O : Type*} (marked : Set O) : ¬ AllMarked ∅ marked := by
  simp [AllMarked]

theorem one_empty {O : Type*} (marked : Set O) : ¬ OneMarked ∅ marked := by
  rintro ⟨u, _, heq⟩
  have : u ∈ (∅ : Set O) := by rw [heq]; simp
  exact this

theorem some_singleton {O : Type*} (marked : Set O) (u : O) :
    SomeMarked {u} marked ↔ u ∈ marked := by
  simp [SomeMarked, Set.inter_comm]

theorem all_singleton {O : Type*} (marked : Set O) (u : O) :
    AllMarked {u} marked ↔ u ∈ marked := by
  simp [AllMarked]

theorem one_singleton {O : Type*} (marked : Set O) (u : O) :
    OneMarked {u} marked ↔ u ∈ marked := by
  constructor
  · rintro ⟨v, hv, heq⟩
    have huv : u = v := by
      have : u ∈ ({v} : Set O) := by rw [← heq]; simp
      exact Set.mem_singleton_iff.mp this
    simpa only [huv] using hv
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem some_pair {O : Type*} (marked : Set O) (u v : O) :
    SomeMarked {u, v} marked ↔ u ∈ marked ∨ v ∈ marked := by
  constructor
  · rintro ⟨x, hx, hm⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact Or.inl hm
    · have hxv := Set.mem_singleton_iff.mp hx
      exact Or.inr (hxv ▸ hm)
  · rintro (hu | hv)
    · exact ⟨u, by simp, hu⟩
    · exact ⟨v, by simp, hv⟩

theorem all_pair {O : Type*} (marked : Set O) (u v : O) :
    AllMarked {u, v} marked ↔ u ∈ marked ∧ v ∈ marked := by
  simp [AllMarked, Set.insert_subset_iff]

theorem distinct_pair_not_one {O : Type*} (marked : Set O) (u v : O)
    (huv : u ≠ v) : ¬ OneMarked {u, v} marked := by
  rintro ⟨t, _, heq⟩
  have hut : u = t := by
    have : u ∈ ({t} : Set O) := by rw [← heq]; simp
    exact Set.mem_singleton_iff.mp this
  have hvt : v = t := by
    have : v ∈ ({t} : Set O) := by rw [← heq]; simp
    exact Set.mem_singleton_iff.mp this
  exact huv (hut.trans hvt.symm)

theorem mixed_fusion {O : Type*} (marked : Set O) (u v : O)
    (hu : u ∈ marked) (hv : v ∉ marked) :
    SomeMarked {u, v} marked ∧ ¬ AllMarked {u, v} marked ∧
      ¬ OneMarked {u, v} marked := by
  have huv : u ≠ v := fun h => hv (h ▸ hu)
  exact ⟨(some_pair marked u v).mpr (Or.inl hu),
    fun h => hv ((all_pair marked u v).mp h).2,
    distinct_pair_not_one marked u v huv⟩

theorem marked_fusion {O : Type*} (marked : Set O) (u v : O)
    (hu : u ∈ marked) (hv : v ∈ marked) (huv : u ≠ v) :
    SomeMarked {u, v} marked ∧ AllMarked {u, v} marked ∧
      ¬ OneMarked {u, v} marked :=
  ⟨(some_pair marked u v).mpr (Or.inl hu),
    (all_pair marked u v).mpr ⟨hu, hv⟩,
    distinct_pair_not_one marked u v huv⟩

theorem singleton_agreement {O : Type*} (marked : Set O) (u : O) :
    (SomeMarked {u} marked ↔ AllMarked {u} marked) ∧
      (AllMarked {u} marked ↔ OneMarked {u} marked) := by
  rw [some_singleton, all_singleton, one_singleton]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem two_loci_cost (w : ℝ) : w + w = 2 * w := by ring

theorem global_flag_sum {I : Type*} [Fintype I]
    (w lam : ℝ) (activation pressure : I → ℝ) :
    (∑ i, w * (1 * pressure i + lam * (1 - 1) * activation i * pressure i)) =
      w * ∑ i, pressure i := by
  simp [Finset.mul_sum]

def Saturated (w : ℝ) (r : ℕ) : ℝ := w * (min r 1 : ℕ)

def Additive (w : ℝ) (r : ℕ) : ℝ := w * (r : ℝ)

theorem saturated_zero (w : ℝ) : Saturated w 0 = 0 := by
  simp [Saturated]

theorem saturated_positive (w : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    Saturated w r = w := by
  simp [Saturated, min_eq_right hr]

theorem partial_repair_retains_saturation (w : ℝ) (r j : ℕ)
    (hr : 2 ≤ r) (_hj : 1 ≤ j) (hjr : j < r) :
    Saturated w (r - j) = Saturated w r := by
  have hremaining : 1 ≤ r - j := by omega
  rw [saturated_positive w (r - j) hremaining,
    saturated_positive w r (by omega)]

theorem saturated_partial_repair_worse (w fidelity delta : ℝ) (r j : ℕ)
    (hr : 2 ≤ r) (hj : 1 ≤ j) (hjr : j < r) (hd : 0 < delta) :
    fidelity + Saturated w r < fidelity + delta + Saturated w (r - j) := by
  rw [partial_repair_retains_saturation w r j hr hj hjr]
  linarith

theorem additive_saving (w : ℝ) (r j : ℕ) (hj : j ≤ r) :
    Additive w r - Additive w (r - j) = (j : ℝ) * w := by
  unfold Additive
  rw [Nat.cast_sub hj]
  ring

theorem additive_partial_repair_improves_iff (w fidelity delta : ℝ) (r j : ℕ)
    (hj : j ≤ r) :
    (fidelity + delta + Additive w (r - j) < fidelity + Additive w r) ↔
      delta < (j : ℝ) * w := by
  have h := additive_saving w r j hj
  constructor <;> intro hlt <;> linarith

theorem no_multiplicity_no_difference (w : ℝ) (r : ℕ) (hr : r ≤ 1) :
    Saturated w r = Additive w r := by
  simp [Saturated, Additive, min_eq_left hr]

#print axioms some_empty
#print axioms all_empty
#print axioms one_empty
#print axioms some_singleton
#print axioms all_singleton
#print axioms one_singleton
#print axioms some_pair
#print axioms all_pair
#print axioms distinct_pair_not_one
#print axioms mixed_fusion
#print axioms marked_fusion
#print axioms singleton_agreement
#print axioms two_loci_cost
#print axioms global_flag_sum
#print axioms saturated_zero
#print axioms saturated_positive
#print axioms partial_repair_retains_saturation
#print axioms saturated_partial_repair_worse
#print axioms additive_saving
#print axioms additive_partial_repair_improves_iff
#print axioms no_multiplicity_no_difference

end MSRHerancaSaturacao
