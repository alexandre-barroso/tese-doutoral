import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Prod
import Mathlib.Tactic.Linarith

namespace MSRComposicaoMinimos

universe u v w z

inductive Reach {X : Type u} (R : X → X → Prop) : X → X → Prop
  | refl (x : X) : Reach R x x
  | tail {x y z : X} : Reach R x y → R y z → Reach R x z

namespace Reach

variable {X : Type u} {Y : Type v} {R : X → X → Prop} {S : Y → Y → Prop}

theorem single {x y : X} (h : R x y) : Reach R x y :=
  .tail (.refl x) h

theorem trans {x y z : X} (h : Reach R x y) (k : Reach R y z) : Reach R x z := by
  induction k with
  | refl => exact h
  | tail _ hyz ih => exact .tail ih hyz

theorem mapReach (f : X → Y)
    (hf : ∀ x y, R x y → Reach S (f x) (f y))
    {x y : X} (h : Reach R x y) : Reach S (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (hf _ _ hstep)

theorem map (f : X → Y) (hf : ∀ x y, R x y → S (f x) (f y))
    {x y : X} (h : Reach R x y) : Reach S (f x) (f y) :=
  h.mapReach f (fun x y hxy => single (hf x y hxy))

end Reach

def ProductStep {X : Type u} {Y : Type v}
    (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) : Prop :=
  (R a.1 b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ S a.2 b.2)

theorem product_reach_iff {X : Type u} {Y : Type v}
    (R : X → X → Prop) (S : Y → Y → Prop) (a b : X × Y) :
    Reach (ProductStep R S) a b ↔ Reach R a.1 b.1 ∧ Reach S a.2 b.2 := by
  constructor
  · intro h
    constructor
    · exact h.mapReach Prod.fst (by
        intro p q hpq
        rcases hpq with ⟨hR, heq⟩ | ⟨heq, hS⟩
        · exact Reach.single hR
        · rw [heq]
          exact Reach.refl _)
    · exact h.mapReach Prod.snd (by
        intro p q hpq
        rcases hpq with ⟨hR, heq⟩ | ⟨heq, hS⟩
        · rw [heq]
          exact Reach.refl _
        · exact Reach.single hS)
  · rintro ⟨hR, hS⟩
    have first : Reach (ProductStep R S) (a.1, a.2) (b.1, a.2) :=
      hR.map (fun x => (x, a.2)) (fun _ _ h => Or.inl ⟨h, rfl⟩)
    have second : Reach (ProductStep R S) (b.1, a.2) (b.1, b.2) :=
      hS.map (fun y => (b.1, y)) (fun _ _ h => Or.inr ⟨rfl, h⟩)
    exact first.trans second

theorem reach_equiv_iff {X : Type u} {Y : Type v}
    (e : X ≃ Y) (R : X → X → Prop) (S : Y → Y → Prop)
    (hstep : ∀ x y, S (e x) (e y) ↔ R x y) (x y : X) :
    Reach S (e x) (e y) ↔ Reach R x y := by
  constructor
  · intro h
    have hm := h.map e.symm (by
      intro p q hpq
      apply (hstep (e.symm p) (e.symm q)).mp
      simpa using hpq)
    simpa using hm
  · intro h
    exact h.map e (fun p q hpq => (hstep p q).mpr hpq)

def IsMinimum {X : Type u} (cost : X → ℝ) (x : X) : Prop :=
  ∀ y, cost x ≤ cost y

def Argmin {X : Type u} (cost : X → ℝ) : Set X :=
  {x | IsMinimum cost x}

theorem isMinimum_sum_iff {X : Type u} {Y : Type v}
    (p : X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :
    IsMinimum (fun a : X × Y => p a.1 + q a.2) (x, y) ↔
      IsMinimum p x ∧ IsMinimum q y := by
  constructor
  · intro h
    constructor
    · intro x'
      exact le_of_add_le_add_right (h (x', y))
    · intro y'
      exact le_of_add_le_add_left (h (x, y'))
  · rintro ⟨hp, hq⟩ ⟨x', y'⟩
    exact add_le_add (hp x') (hq y')

theorem argmin_product {X : Type u} {Y : Type v}
    (p : X → ℝ) (q : Y → ℝ) :
    Argmin (fun a : X × Y => p a.1 + q a.2) = (Argmin p) ×ˢ (Argmin q) := by
  ext a
  exact isMinimum_sum_iff p q a.1 a.2

theorem argmin_product_nonempty {X : Type u} {Y : Type v}
    (p : X → ℝ) (q : Y → ℝ)
    (hp : (Argmin p).Nonempty) (hq : (Argmin q).Nonempty) :
    (Argmin (fun a : X × Y => p a.1 + q a.2)).Nonempty := by
  rcases hp with ⟨x, hx⟩
  rcases hq with ⟨y, hy⟩
  exact ⟨(x, y), (isMinimum_sum_iff p q x y).mpr ⟨hx, hy⟩⟩

theorem observed_argmin_product {X : Type u} {Y : Type v}
    {A : Type w} {B : Type z} (p : X → ℝ) (q : Y → ℝ)
    (f : X → A) (g : Y → B) :
    (fun a : X × Y => (f a.1, g a.2)) ''
        Argmin (fun a : X × Y => p a.1 + q a.2) =
      (f '' Argmin p) ×ˢ (g '' Argmin q) := by
  ext ab
  constructor
  · rintro ⟨⟨x, y⟩, hxy, hab⟩
    have hm := (isMinimum_sum_iff p q x y).mp hxy
    cases hab
    exact ⟨⟨x, hm.1, rfl⟩, ⟨y, hm.2, rfl⟩⟩
  · rintro ⟨⟨x, hx, hfx⟩, ⟨y, hy, hgy⟩⟩
    refine ⟨(x, y), (isMinimum_sum_iff p q x y).mpr ⟨hx, hy⟩, ?_⟩
    exact Prod.ext hfx hgy

def RestrictedArgmin {X : Type u} (cost : X → ℝ) (allowed : Set X) : Set X :=
  {x | x ∈ allowed ∧ ∀ y, y ∈ allowed → cost x ≤ cost y}

theorem restricted_argmin_eq {X : Type u} (cost : X → ℝ) (allowed : Set X)
    (hne : (Argmin cost).Nonempty) (hkeep : Argmin cost ⊆ allowed) :
    RestrictedArgmin cost allowed = Argmin cost := by
  ext x
  constructor
  · intro hx
    rcases hne with ⟨m, hm⟩
    intro y
    exact le_trans (hx.2 m (hkeep hm)) (hm y)
  · intro hx
    exact ⟨hkeep hx, fun y _ => hx y⟩

theorem isMinimum_equiv_iff {X : Type u} {Y : Type v}
    (e : X ≃ Y) (p : X → ℝ) (q : Y → ℝ)
    (hcost : ∀ x, q (e x) = p x) (x : X) :
    IsMinimum q (e x) ↔ IsMinimum p x := by
  constructor
  · intro h y
    simpa only [hcost] using h (e y)
  · intro h y
    calc
      q (e x) = p x := hcost x
      _ ≤ p (e.symm y) := h _
      _ = q y := by rw [← hcost, e.apply_symm_apply]

theorem argmin_equiv {X : Type u} {Y : Type v}
    (e : X ≃ Y) (p : X → ℝ) (q : Y → ℝ)
    (hcost : ∀ x, q (e x) = p x) : e '' Argmin p = Argmin q := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (isMinimum_equiv_iff e p q hcost x).mpr hx
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    apply (isMinimum_equiv_iff e p q hcost (e.symm y)).mp
    change IsMinimum q y at hy
    simpa only [e.apply_symm_apply] using hy

theorem observed_argmin_equiv {X : Type u} {Y : Type v} {A : Type w}
    (e : X ≃ Y) (p : X → ℝ) (q : Y → ℝ) (f : X → A) (g : Y → A)
    (hcost : ∀ x, q (e x) = p x) (hobs : ∀ x, g (e x) = f x) :
    g '' Argmin q = f '' Argmin p := by
  rw [← argmin_equiv e p q hcost, Set.image_image]
  congr 1
  funext x
  exact hobs x

def Reachable {X : Type u} (R : X → X → Prop) (x : X) :=
  {y : X // Reach R x y}

def reachableProductEquiv {X : Type u} {Y : Type v}
    (R : X → X → Prop) (S : Y → Y → Prop) (a : X) (b : Y) :
    Reachable (ProductStep R S) (a, b) ≃ Reachable R a × Reachable S b where
  toFun z :=
    (⟨z.val.1, ((product_reach_iff R S (a, b) z.val).mp z.property).1⟩,
     ⟨z.val.2, ((product_reach_iff R S (a, b) z.val).mp z.property).2⟩)
  invFun z :=
    ⟨(z.1.val, z.2.val),
      (product_reach_iff R S (a, b) (z.1.val, z.2.val)).mpr
        ⟨z.1.property, z.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem generated_argmin_product {X : Type u} {Y : Type v}
    (R : X → X → Prop) (S : Y → Y → Prop) (a : X) (b : Y)
    (p : X → ℝ) (q : Y → ℝ) :
    (reachableProductEquiv R S a b) ''
        Argmin (fun z : Reachable (ProductStep R S) (a, b) => p z.val.1 + q z.val.2) =
      (Argmin (fun x : Reachable R a => p x.val)) ×ˢ
        (Argmin (fun y : Reachable S b => q y.val)) := by
  calc
    _ = Argmin (fun z : Reachable R a × Reachable S b => p z.1.val + q z.2.val) :=
      argmin_equiv (reachableProductEquiv R S a b) _ _ (fun _ => rfl)
    _ = _ := argmin_product (fun x : Reachable R a => p x.val)
      (fun y : Reachable S b => q y.val)

theorem shared_future_dominance {X : Type u} (future : X → ℝ)
    (a b : ℝ) (hab : a ≤ b) : ∀ x, a + future x ≤ b + future x := by
  intro x
  linarith

theorem shared_future_strict {X : Type u} (future : X → ℝ)
    (a b : ℝ) (hab : a < b) : ∀ x, a + future x < b + future x := by
  intro x
  linarith

#print axioms product_reach_iff
#print axioms reach_equiv_iff
#print axioms isMinimum_sum_iff
#print axioms argmin_product
#print axioms argmin_product_nonempty
#print axioms observed_argmin_product
#print axioms restricted_argmin_eq
#print axioms isMinimum_equiv_iff
#print axioms argmin_equiv
#print axioms observed_argmin_equiv
#print axioms reachableProductEquiv
#print axioms generated_argmin_product
#print axioms shared_future_dominance
#print axioms shared_future_strict

end MSRComposicaoMinimos
