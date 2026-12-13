import Mathlib.Logic.Function.Basic
import Mathlib.Data.Set.Image

universe u v w

namespace MSRFatoracaoTransporte

variable {X : Type u} {Z : Type v} {Y : Type w}

def OnImage (r : X → Z) (x : X) : Set.range r := ⟨r x, ⟨x, rfl⟩⟩

def FiberCompatible (r : X → Z) (q : X → Y) : Prop :=
  ∀ x y, r x = r y → q x = q y

noncomputable def ImageReader (r : X → Z) (q : X → Y) : Set.range r → Y :=
  fun z => q (Classical.choose z.property)

theorem imageReader_apply (r : X → Z) (q : X → Y)
    (h : FiberCompatible r q) (x : X) :
    ImageReader r q (OnImage r x) = q x := by
  apply h
  exact Classical.choose_spec (OnImage r x).property

theorem image_factorization_iff (r : X → Z) (q : X → Y) :
    (∃ g : Set.range r → Y, ∀ x, g (OnImage r x) = q x) ↔
      FiberCompatible r q := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    have hz : OnImage r x = OnImage r y := Subtype.ext hxy
    rw [← hg x, ← hg y, hz]
  · intro h
    exact ⟨ImageReader r q, imageReader_apply r q h⟩

theorem image_factorization_unique (r : X → Z) (q : X → Y)
    (g h : Set.range r → Y)
    (hg : ∀ x, g (OnImage r x) = q x)
    (hh : ∀ x, h (OnImage r x) = q x) : g = h := by
  funext z
  obtain ⟨x, hx⟩ := z.property
  have hz : OnImage r x = z := Subtype.ext hx
  rw [← hz, hg, hh]

theorem admissible_image_factorization (r : X → Z) (q : X → Y)
    (allowed : (Set.range r → Y) → Prop) (hc : FiberCompatible r q) :
    (∃ g, allowed g ∧ ∀ x, g (OnImage r x) = q x) ↔
      allowed (ImageReader r q) := by
  constructor
  · rintro ⟨g, hg, hq⟩
    have heq := image_factorization_unique r q g (ImageReader r q)
      hq (imageReader_apply r q hc)
    simpa only [heq] using hg
  · intro h
    exact ⟨ImageReader r q, h, imageReader_apply r q hc⟩

theorem restricted_reader_iff (r : X → Z) (q : X → Y)
    (allowed : (Z → Y) → Prop) :
    (∃ h, allowed h ∧ ∀ x, h (r x) = q x) ↔
      FiberCompatible r q ∧
        ∃ h, allowed h ∧ ∀ z : Set.range r, h z.val = ImageReader r q z := by
  constructor
  · rintro ⟨h, ha, hq⟩
    refine ⟨?_, h, ha, ?_⟩
    · intro x y hxy
      rw [← hq x, ← hq y, hxy]
    · intro z
      unfold ImageReader
      rw [← hq]
      exact congrArg h (Classical.choose_spec z.property).symm
  · rintro ⟨hc, h, ha, hh⟩
    refine ⟨h, ha, ?_⟩
    intro x
    exact (hh (OnImage r x)).trans (imageReader_apply r q hc x)

noncomputable def Descend (r : X → Z) (a : X → X)
    (_h : FiberCompatible r (r ∘ a)) : Set.range r → Set.range r :=
  fun z => OnImage r (a (Classical.choose z.property))

theorem descend_step (r : X → Z) (a : X → X)
    (h : FiberCompatible r (r ∘ a)) (x : X) :
    Descend r a h (OnImage r x) = OnImage r (a x) := by
  apply Subtype.ext
  exact h _ _ (Classical.choose_spec (OnImage r x).property)

theorem descent_iff (r : X → Z) (a : X → X) :
    (∃ b : Set.range r → Set.range r,
      ∀ x, b (OnImage r x) = OnImage r (a x)) ↔
      FiberCompatible r (r ∘ a) := by
  constructor
  · rintro ⟨b, hb⟩ x y hxy
    have hz : OnImage r x = OnImage r y := Subtype.ext hxy
    have heq : OnImage r (a x) = OnImage r (a y) := by
      rw [← hb x, ← hb y, hz]
    exact congrArg Subtype.val heq
  · intro h
    exact ⟨Descend r a h, descend_step r a h⟩

theorem descent_unique (r : X → Z) (a : X → X)
    (b c : Set.range r → Set.range r)
    (hb : ∀ x, b (OnImage r x) = OnImage r (a x))
    (hc : ∀ x, c (OnImage r x) = OnImage r (a x)) : b = c :=
  image_factorization_unique r (OnImage r ∘ a) b c hb hc

theorem injective_fiber_compatible (r : X → Z) (hr : Function.Injective r)
    (a : X → X) : FiberCompatible r (r ∘ a) := by
  intro x y hxy
  exact congrArg (r ∘ a) (hr hxy)

noncomputable def Conjugate (r : X → Z) (hr : Function.Injective r)
    (a : X → X) : Set.range r → Set.range r :=
  Descend r a (injective_fiber_compatible r hr a)

theorem conjugate_step (r : X → Z) (hr : Function.Injective r)
    (a : X → X) (x : X) :
    Conjugate r hr a (OnImage r x) = OnImage r (a x) :=
  descend_step r a (injective_fiber_compatible r hr a) x

def Run {A : Type*} (f : A → A) : Nat → A → A
  | 0, x => x
  | n + 1, x => f (Run f n x)

theorem descent_run (r : X → Z) (a : X → X)
    (b : Set.range r → Set.range r)
    (h : ∀ x, b (OnImage r x) = OnImage r (a x))
    (n : Nat) (x : X) :
    Run b n (OnImage r x) = OnImage r (Run a n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change b (Run b n (OnImage r x)) = OnImage r (a (Run a n x))
    rw [ih, h]

theorem conjugate_run (r : X → Z) (hr : Function.Injective r)
    (a : X → X) (n : Nat) (x : X) :
    Run (Conjugate r hr a) n (OnImage r x) = OnImage r (Run a n x) :=
  descent_run r a (Conjugate r hr a) (conjugate_step r hr a) n x

theorem observed_descent_run (r : X → Z) (a : X → X)
    (b : Set.range r → Set.range r) (qa : X → Y)
    (qb : Set.range r → Y)
    (hstep : ∀ x, b (OnImage r x) = OnImage r (a x))
    (hobs : ∀ x, qb (OnImage r x) = qa x) (n : Nat) (x : X) :
    qb (Run b n (OnImage r x)) = qa (Run a n x) := by
  rw [descent_run r a b hstep n x, hobs]

theorem collision_prevents_descent (r : X → Z) (a : X → X)
    {x y : X} (hxy : r x = r y) (hnext : r (a x) ≠ r (a y)) :
    ¬ ∃ b : Set.range r → Set.range r,
      ∀ z, b (OnImage r z) = OnImage r (a z) := by
  intro h
  exact hnext ((descent_iff r a).mp h x y hxy)

#print axioms imageReader_apply
#print axioms image_factorization_iff
#print axioms image_factorization_unique
#print axioms admissible_image_factorization
#print axioms restricted_reader_iff
#print axioms descend_step
#print axioms descent_iff
#print axioms descent_unique
#print axioms injective_fiber_compatible
#print axioms conjugate_step
#print axioms descent_run
#print axioms conjugate_run
#print axioms observed_descent_run
#print axioms collision_prevents_descent

end MSRFatoracaoTransporte
