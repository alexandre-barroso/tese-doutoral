import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MSRCompartilhamento

open Finset

variable {C H : Type*} [Fintype C] [Nonempty H]

def Risk (pi : C → ℝ) (loss : C → H → ℝ) (h : H) : ℝ :=
  ∑ c, pi c * loss c h

def LocalReference (pi m : C → ℝ) : ℝ := ∑ c, pi c * m c

def Kappa (pi m : C → ℝ) (common : ℝ) : ℝ := common - LocalReference pi m

theorem finite_positive_floor (pi : C → ℝ) (hp : ∀ c, 0 < pi c) :
    ∃ d : ℝ, 0 < d ∧ ∀ c, d ≤ pi c := by
  classical
  have hf : ∀ s : Finset C, ∃ d : ℝ, 0 < d ∧ ∀ c ∈ s, d ≤ pi c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨d, hd, hbound⟩ := ih
      refine ⟨min (pi a) d, lt_min (hp a) hd, ?_⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hbound c hc)
  obtain ⟨d, hd, hb⟩ := hf Finset.univ
  exact ⟨d, hd, fun c => hb c (Finset.mem_univ c)⟩

omit [Nonempty H] in
theorem glb_approximable (f : H → ℝ) (m : ℝ)
    (hglb : IsGLB (Set.range f) m) {e : ℝ} (he : 0 < e) :
    ∃ h, f h < m + e := by
  by_contra hn
  have hlower : m + e ∈ lowerBounds (Set.range f) := by
    rintro y ⟨h, rfl⟩
    exact le_of_not_gt (fun hh => hn ⟨h, hh⟩)
  have := hglb.2 hlower
  linarith

omit [Fintype C] [Nonempty H] in
theorem local_lower (loss : C → H → ℝ) (m : C → ℝ)
    (hl : ∀ c, IsGLB (Set.range (loss c)) (m c)) (c : C) (h : H) :
    m c ≤ loss c h := (hl c).1 ⟨h, rfl⟩

omit [Nonempty H] in
theorem kappa_nonnegative (pi : C → ℝ) (loss : C → H → ℝ)
    (m : C → ℝ) (common : ℝ) (hp : ∀ c, 0 ≤ pi c)
    (hl : ∀ c, IsGLB (Set.range (loss c)) (m c))
    (hc : IsGLB (Set.range (Risk pi loss)) common) :
    0 ≤ Kappa pi m common := by
  apply sub_nonneg.mpr
  apply hc.2
  rintro y ⟨h, rfl⟩
  exact Finset.sum_le_sum (fun c _ =>
    mul_le_mul_of_nonneg_left (local_lower loss m hl c h) (hp c))

omit [Nonempty H] in
theorem excess_identity (pi : C → ℝ) (loss : C → H → ℝ)
    (m : C → ℝ) (h : H) :
    (∑ c, pi c * (loss c h - m c)) = Risk pi loss h - LocalReference pi m := by
  simp only [Risk, LocalReference, mul_sub, Finset.sum_sub_distrib]

omit [Nonempty H] in
theorem kappa_zero_iff (pi : C → ℝ) (loss : C → H → ℝ)
    (m : C → ℝ) (common : ℝ) (hp : ∀ c, 0 < pi c)
    (hsum : ∑ c, pi c = 1)
    (hl : ∀ c, IsGLB (Set.range (loss c)) (m c))
    (hc : IsGLB (Set.range (Risk pi loss)) common) :
    Kappa pi m common = 0 ↔
      ∀ e : ℝ, 0 < e → ∃ h : H, ∀ c, loss c h < m c + e := by
  classical
  constructor
  · intro hz e he
    obtain ⟨d, hd, hdp⟩ := finite_positive_floor pi hp
    obtain ⟨h, hh⟩ := glb_approximable (Risk pi loss) common hc (mul_pos he hd)
    refine ⟨h, ?_⟩
    intro c
    have hterm : pi c * (loss c h - m c) ≤
        ∑ j, pi j * (loss j h - m j) := by
      exact Finset.single_le_sum
        (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (local_lower loss m hl j h)))
        (Finset.mem_univ c)
    rw [excess_identity] at hterm
    have hz' : common = LocalReference pi m := sub_eq_zero.mp hz
    have htarget : pi c * (loss c h - m c) < pi c * e := by
      have hde : e * d ≤ e * pi c := mul_le_mul_of_nonneg_left (hdp c) he.le
      rw [hz'] at hh
      nlinarith
    by_contra hnot
    have hdiff : e ≤ loss c h - m c := by linarith
    have hreverse := mul_le_mul_of_nonneg_left hdiff (hp c).le
    linarith
  · intro hs
    have hk := kappa_nonnegative pi loss m common (fun c => (hp c).le) hl hc
    by_contra hz
    have hpositive : 0 < Kappa pi m common := lt_of_le_of_ne hk (Ne.symm hz)
    obtain ⟨h, hh⟩ := hs (Kappa pi m common / 2) (half_pos hpositive)
    have hbound : Risk pi loss h ≤ LocalReference pi m + Kappa pi m common / 2 := by
      calc
        Risk pi loss h ≤ ∑ c, pi c * (m c + Kappa pi m common / 2) := by
          exact Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left (hh c).le (hp c).le)
        _ = LocalReference pi m + Kappa pi m common / 2 := by
          simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, LocalReference]
    have hcommon : common ≤ Risk pi loss h := hc.1 ⟨h, rfl⟩
    unfold Kappa at *
    linarith

omit [Nonempty H] in
theorem attained_zero_is_simultaneous (pi : C → ℝ) (loss : C → H → ℝ)
    (m : C → ℝ) (common : ℝ) (hp : ∀ c, 0 < pi c)
    (hl : ∀ c, IsGLB (Set.range (loss c)) (m c))
    (hstar : H) (hattain : Risk pi loss hstar = common)
    (hz : Kappa pi m common = 0) : ∀ c, loss c hstar = m c := by
  classical
  intro c
  have hsum : (∑ j, pi j * (loss j hstar - m j)) = 0 := by
    rw [excess_identity, hattain]
    exact hz
  have hterm : pi c * (loss c hstar - m c) ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (hp j).le (sub_nonneg.mpr (local_lower loss m hl j hstar)))
      (Finset.mem_univ c)
  have he : loss c hstar - m c ≤ 0 := by
    by_contra hnot
    have hpositive := mul_pos (hp c) (lt_of_not_ge hnot)
    linarith
  have hlower := local_lower loss m hl c hstar
  linarith

noncomputable def LocalInfimum (loss : C → H → ℝ) (c : C) : ℝ :=
  sInf (Set.range (loss c))

noncomputable def CommonInfimum (pi : C → ℝ) (loss : C → H → ℝ) : ℝ :=
  sInf (Set.range (Risk pi loss))

omit [Fintype C] in
theorem localInfimum_isGLB (loss : C → H → ℝ)
    (hb : ∀ c, BddBelow (Set.range (loss c))) (c : C) :
    IsGLB (Set.range (loss c)) (LocalInfimum loss c) := by
  apply isGLB_csInf
  · obtain ⟨h⟩ := ‹Nonempty H›
    exact ⟨loss c h, h, rfl⟩
  · exact hb c

theorem risk_bounded_below (pi : C → ℝ) (loss : C → H → ℝ)
    (hp : ∀ c, 0 ≤ pi c) (hb : ∀ c, BddBelow (Set.range (loss c))) :
    BddBelow (Set.range (Risk pi loss)) := by
  refine ⟨LocalReference pi (LocalInfimum loss), ?_⟩
  rintro y ⟨h, rfl⟩
  exact Finset.sum_le_sum (fun c _ => mul_le_mul_of_nonneg_left
    (local_lower loss (LocalInfimum loss) (localInfimum_isGLB loss hb) c h) (hp c))

theorem commonInfimum_isGLB (pi : C → ℝ) (loss : C → H → ℝ)
    (hp : ∀ c, 0 ≤ pi c) (hb : ∀ c, BddBelow (Set.range (loss c))) :
    IsGLB (Set.range (Risk pi loss)) (CommonInfimum pi loss) := by
  apply isGLB_csInf
  · obtain ⟨h⟩ := ‹Nonempty H›
    exact ⟨Risk pi loss h, h, rfl⟩
  · exact risk_bounded_below pi loss hp hb

theorem infimum_kappa_nonnegative (pi : C → ℝ) (loss : C → H → ℝ)
    (hp : ∀ c, 0 ≤ pi c) (hb : ∀ c, BddBelow (Set.range (loss c))) :
    0 ≤ Kappa pi (LocalInfimum loss) (CommonInfimum pi loss) :=
  kappa_nonnegative pi loss (LocalInfimum loss) (CommonInfimum pi loss) hp
    (localInfimum_isGLB loss hb) (commonInfimum_isGLB pi loss hp hb)

theorem infimum_kappa_zero_iff (pi : C → ℝ) (loss : C → H → ℝ)
    (hp : ∀ c, 0 < pi c) (hsum : ∑ c, pi c = 1)
    (hb : ∀ c, BddBelow (Set.range (loss c))) :
    Kappa pi (LocalInfimum loss) (CommonInfimum pi loss) = 0 ↔
      ∀ e : ℝ, 0 < e → ∃ h : H, ∀ c, loss c h < LocalInfimum loss c + e :=
  kappa_zero_iff pi loss (LocalInfimum loss) (CommonInfimum pi loss) hp hsum
    (localInfimum_isGLB loss hb) (commonInfimum_isGLB pi loss (fun c => (hp c).le) hb)

theorem infimum_attained_zero_is_simultaneous (pi : C → ℝ) (loss : C → H → ℝ)
    (hp : ∀ c, 0 < pi c) (hb : ∀ c, BddBelow (Set.range (loss c)))
    (hstar : H) (hattain : Risk pi loss hstar = CommonInfimum pi loss)
    (hz : Kappa pi (LocalInfimum loss) (CommonInfimum pi loss) = 0) :
    ∀ c, loss c hstar = LocalInfimum loss c :=
  attained_zero_is_simultaneous pi loss (LocalInfimum loss) (CommonInfimum pi loss)
    hp (localInfimum_isGLB loss hb) hstar hattain hz

#print axioms finite_positive_floor
#print axioms glb_approximable
#print axioms local_lower
#print axioms kappa_nonnegative
#print axioms excess_identity
#print axioms kappa_zero_iff
#print axioms attained_zero_is_simultaneous
#print axioms localInfimum_isGLB
#print axioms risk_bounded_below
#print axioms commonInfimum_isGLB
#print axioms infimum_kappa_nonnegative
#print axioms infimum_kappa_zero_iff
#print axioms infimum_attained_zero_is_simultaneous

end MSRCompartilhamento
