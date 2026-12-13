import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Basic

namespace MSRCongruenciaContextual

universe u v w z

structure Signature (S : Type u) where
  Op : Type v
  arity : Op → Nat
  input : (f : Op) → Fin (arity f) → S
  output : Op → S

variable {S : Type u} (sig : Signature.{u, v} S) (X : S → Type w)

abbrev Arguments (f : sig.Op) := (i : Fin (sig.arity f)) → X (sig.input f i)

abbrev Operations := (f : sig.Op) → Arguments sig X f → Option (X (sig.output f))

inductive Context : S → S → Type (max u v w)
  | hole (s : S) : Context s s
  | app {s : S} (f : sig.Op) (i : Fin (sig.arity f))
      (parameters : Arguments sig X f) (inner : Context s (sig.input f i)) :
      Context s (sig.output f)

variable {sig X}

noncomputable def evaluate (ops : Operations sig X) {s t : S}
    (c : Context sig X s t) (x : X s) : Option (X t) :=
  match c with
  | .hole _ => some x
  | .app f i parameters inner =>
    (evaluate ops inner x).bind fun y => ops f (Function.update parameters i y)

def compose {s t : S} (c : Context sig X s t) :
    {q : S} → Context sig X t q → Context sig X s q
  | _, .hole _ => c
  | _, .app f i parameters inner => .app f i parameters (compose c inner)

theorem compose_identity_right {s t : S} (c : Context sig X s t) :
    compose c (.hole t) = c := rfl

theorem compose_identity_left {s t : S} (c : Context sig X s t) :
    compose (.hole s) c = c := by
  induction c with
  | hole => rfl
  | app f i parameters inner ih => simp only [compose, ih]

theorem compose_associative {s t q r : S}
    (a : Context sig X s t) (b : Context sig X t q) (c : Context sig X q r) :
    compose (compose a b) c = compose a (compose b c) := by
  induction c with
  | hole => rfl
  | app f i parameters inner ih => simp only [compose, ih]

theorem evaluate_compose (ops : Operations sig X) {s t q : S}
    (a : Context sig X s t) (b : Context sig X t q) (x : X s) :
    evaluate ops (compose a b) x =
      (evaluate ops a x).bind (fun y => evaluate ops b y) := by
  induction b with
  | hole => simp [compose, evaluate]
  | app f i parameters inner ih =>
    simp only [compose, evaluate, ih, Option.bind_assoc]

def RelatedOption {A : Type*} (R : A → A → Prop) : Option A → Option A → Prop
  | none, none => True
  | some x, some y => R x y
  | _, _ => False

theorem relatedOption_reflexive {A : Type*} {R : A → A → Prop}
    (hr : ∀ x, R x x) (a : Option A) : RelatedOption R a a := by
  cases a with
  | none => trivial
  | some x => exact hr x

theorem relatedOption_transitive {A : Type*} {R : A → A → Prop}
    (ht : ∀ {x y z}, R x y → R y z → R x z) {a b c : Option A}
    (hab : RelatedOption R a b) (hbc : RelatedOption R b c) : RelatedOption R a c := by
  cases a <;> cases b <;> cases c <;> simp_all only [RelatedOption]
  exact ht hab hbc

theorem relatedOption_observed {A B : Type*} {R : A → A → Prop} (o : A → B)
    (ho : ∀ x y, R x y → o x = o y) {a b : Option A}
    (h : RelatedOption R a b) : a.map o = b.map o := by
  cases a with
  | none => cases b <;> simp_all [RelatedOption]
  | some x =>
    cases b with
    | none => exact False.elim h
    | some y => exact congrArg some (ho x y h)

variable {A : S → Type z}

def ContextualEq (ops : Operations sig X) (observe : (s : S) → X s → A s)
    {s : S} (x y : X s) : Prop :=
  ∀ (t : S) (c : Context sig X s t),
    (evaluate ops c x).map (observe t) = (evaluate ops c y).map (observe t)

theorem contextual_equivalence (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) :
    Equivalence (ContextualEq ops observe (s := s)) := by
  constructor
  · intro x t c
    rfl
  · intro x y h t c
    exact (h t c).symm
  · intro x y q hxy hyq t c
    exact (hxy t c).trans (hyq t c)

theorem contextual_preserves_observation (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} {x y : X s}
    (h : ContextualEq ops observe x y) : observe s x = observe s y := by
  have hh := h s (.hole s)
  simpa only [evaluate, Option.map_some, Option.some.injEq] using hh

structure StrongCongruence (ops : Operations sig X)
    (R : (s : S) → X s → X s → Prop) : Prop where
  equivalence : ∀ s, Equivalence (R s)
  compatible : ∀ f a b, (∀ i, R (sig.input f i) (a i) (b i)) →
    RelatedOption (R (sig.output f)) (ops f a) (ops f b)

def InObservationKernels (observe : (s : S) → X s → A s)
    (R : (s : S) → X s → X s → Prop) : Prop :=
  ∀ s x y, R s x y → observe s x = observe s y

theorem contextual_evaluate (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s t : S} {x y : X s}
    (h : ContextualEq ops observe x y) (c : Context sig X s t) :
    RelatedOption (ContextualEq ops observe (s := t))
      (evaluate ops c x) (evaluate ops c y) := by
  cases hx : evaluate ops c x with
  | none =>
    cases hy : evaluate ops c y with
    | none => trivial
    | some b => have hh := h t c; simp [hx, hy] at hh
  | some a =>
    cases hy : evaluate ops c y with
    | none => have hh := h t c; simp [hx, hy] at hh
    | some b =>
      change ContextualEq ops observe a b
      intro q d
      have hh := h q (compose c d)
      simpa only [evaluate_compose, hx, hy, Option.bind_some] using hh

theorem contextual_one_coordinate (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op)
    (i : Fin (sig.arity f)) (parameters : Arguments sig X f)
    {x y : X (sig.input f i)} (h : ContextualEq ops observe x y) :
    RelatedOption (ContextualEq ops observe (s := sig.output f))
      (ops f (Function.update parameters i x))
      (ops f (Function.update parameters i y)) := by
  simpa only [evaluate, Option.bind_some] using
    contextual_evaluate ops observe h (.app f i parameters (.hole (sig.input f i)))

theorem finite_coordinate_replacement {n : Nat} {B : Fin n → Type*} {Y : Type*}
    (R : (i : Fin n) → B i → B i → Prop) (T : Y → Y → Prop)
    (hrefl : ∀ y, T y y)
    (htrans : ∀ {x y z}, T x y → T y z → T x z)
    (run : ((i : Fin n) → B i) → Y)
    (hstep : ∀ parameters i (x y : B i), R i x y →
      T (run (Function.update parameters i x)) (run (Function.update parameters i y)))
    (a b : (i : Fin n) → B i) (hab : ∀ i, R i (a i) (b i)) :
    T (run a) (run b) := by
  classical
  let blend (s : Finset (Fin n)) : (i : Fin n) → B i :=
    fun i => if i ∈ s then b i else a i
  have hall : ∀ s, T (run a) (run (blend s)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [blend] using hrefl (run a)
    | @insert i s hi ih =>
      have hleft : Function.update (blend s) i (a i) = blend s := by
        funext j
        by_cases hj : j = i
        · subst j; simp [blend, hi]
        · simp [Function.update_of_ne hj]
      have hright : Function.update (blend s) i (b i) = blend (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [blend]
        · simp [blend, hj]
      have hh := hstep (blend s) i (a i) (b i) (hab i)
      rw [hleft, hright] at hh
      exact htrans ih hh
  simpa [blend] using hall Finset.univ

theorem contextual_strong_congruence (ops : Operations sig X)
    (observe : (s : S) → X s → A s) :
    StrongCongruence ops (fun s => ContextualEq ops observe (s := s)) := by
  refine ⟨contextual_equivalence ops observe, ?_⟩
  intro f a b hab
  exact finite_coordinate_replacement
    (fun i => ContextualEq ops observe (s := sig.input f i))
    (RelatedOption (ContextualEq ops observe (s := sig.output f)))
    (relatedOption_reflexive (contextual_equivalence ops observe _).refl)
    (fun h k => relatedOption_transitive
      (fun {a b c} hab hbc t d => (hab t d).trans (hbc t d)) h k)
    (ops f) (fun parameters i x y h => contextual_one_coordinate ops observe f i parameters h)
    a b hab

theorem contextual_operation_domain (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op) (a b : Arguments sig X f)
    (hab : ∀ i, ContextualEq ops observe (a i) (b i)) :
    ops f a = none ↔ ops f b = none := by
  have hh := (contextual_strong_congruence ops observe).compatible f a b hab
  cases ha : ops f a <;> cases hb : ops f b <;> simp_all [RelatedOption]

theorem contextual_operation_results (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op) (a b : Arguments sig X f)
    (hab : ∀ i, ContextualEq ops observe (a i) (b i))
    {x y : X (sig.output f)} (ha : ops f a = some x) (hb : ops f b = some y) :
    ContextualEq ops observe x y := by
  have hh := (contextual_strong_congruence ops observe).compatible f a b hab
  simpa only [ha, hb, RelatedOption] using hh

theorem strong_congruence_evaluate (ops : Operations sig X)
    (R : (s : S) → X s → X s → Prop) (hR : StrongCongruence ops R)
    {s t : S} (c : Context sig X s t) {x y : X s} (hxy : R s x y) :
    RelatedOption (R t) (evaluate ops c x) (evaluate ops c y) := by
  classical
  induction c with
  | hole => exact hxy
  | app f i parameters inner ih =>
    simp only [evaluate]
    cases hx : evaluate ops inner x with
    | none =>
      cases hy : evaluate ops inner y with
      | none => trivial
      | some b => simp only [hx, hy, RelatedOption] at ih
    | some a =>
      cases hy : evaluate ops inner y with
      | none => simp only [hx, hy, RelatedOption] at ih
      | some b =>
        simp only [Option.bind_some]
        have hab : R (sig.input f i) a b := by
          simpa only [hx, hy, RelatedOption] using ih
        apply hR.compatible
        intro j
        by_cases hj : j = i
        · subst j; simpa using hab
        · simp only [Function.update_of_ne hj]
          exact (hR.equivalence _).refl _

theorem contextual_maximal (ops : Operations sig X)
    (observe : (s : S) → X s → A s)
    (R : (s : S) → X s → X s → Prop) (hR : StrongCongruence ops R)
    (hobs : InObservationKernels observe R) :
    ∀ s x y, R s x y → ContextualEq ops observe x y := by
  intro s x y hxy t c
  exact relatedOption_observed (observe t) (hobs t)
    (strong_congruence_evaluate ops R hR c hxy)

theorem contextual_is_greatest (ops : Operations sig X)
    (observe : (s : S) → X s → A s) :
    StrongCongruence ops (fun s => ContextualEq ops observe (s := s)) ∧
      InObservationKernels observe (fun s => ContextualEq ops observe (s := s)) ∧
      ∀ R, StrongCongruence ops R → InObservationKernels observe R →
        ∀ s x y, R s x y → ContextualEq ops observe x y := by
  exact ⟨contextual_strong_congruence ops observe,
    fun _ _ _ h => contextual_preserves_observation ops observe h,
    fun R hR ho => contextual_maximal ops observe R hR ho⟩

def contextualSetoid (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) : Setoid (X s) where
  r := ContextualEq ops observe
  iseqv := contextual_equivalence ops observe s

abbrev QuotientState (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) :=
  Quotient (contextualSetoid ops observe s)

def project (ops : Operations sig X) (observe : (s : S) → X s → A s)
    {s : S} (x : X s) : QuotientState ops observe s :=
  Quotient.mk (contextualSetoid ops observe s) x

theorem project_eq_iff (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (x y : X s) :
    project ops observe x = project ops observe y ↔ ContextualEq ops observe x y := by
  constructor
  · exact Quotient.exact
  · intro h
    exact @Quotient.sound _ (contextualSetoid ops observe s) x y h

theorem quotient_has_representative (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (q : QuotientState ops observe s) :
    ∃ x : X s, project ops observe x = q := by
  induction q using Quotient.ind with
  | _ x => exact ⟨x, rfl⟩

noncomputable def representative (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (q : QuotientState ops observe s) : X s :=
  Classical.choose (quotient_has_representative ops observe q)

theorem project_representative (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (q : QuotientState ops observe s) :
    project ops observe (representative ops observe q) = q :=
  Classical.choose_spec (quotient_has_representative ops observe q)

def quotientObserve (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) : QuotientState ops observe s → A s :=
  Quotient.lift (observe s) (fun _ _ h => contextual_preserves_observation ops observe h)

theorem quotientObserve_project (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) (x : X s) :
    quotientObserve ops observe s (project ops observe x) = observe s x := rfl

theorem quotientObserve_unique (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (s : S) (g : QuotientState ops observe s → A s)
    (hg : ∀ x, g (project ops observe x) = observe s x) :
    g = quotientObserve ops observe s := by
  funext q
  obtain ⟨x, rfl⟩ := quotient_has_representative ops observe q
  exact hg x

theorem projected_option_eq_iff (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (a b : Option (X s)) :
    a.map (project ops observe) = b.map (project ops observe) ↔
      RelatedOption (ContextualEq ops observe (s := s)) a b := by
  cases a <;> cases b <;> simp [RelatedOption, project_eq_iff]

noncomputable def quotientOperation (ops : Operations sig X)
    (observe : (s : S) → X s → A s) : Operations sig (QuotientState ops observe) :=
  fun f q => (ops f (fun i => representative ops observe (q i))).map (project ops observe)

theorem quotientOperation_representatives (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op)
    (q : Arguments sig (QuotientState ops observe) f) (a : Arguments sig X f)
    (ha : ∀ i, project ops observe (a i) = q i) :
    quotientOperation ops observe f q = (ops f a).map (project ops observe) := by
  unfold quotientOperation
  apply (projected_option_eq_iff ops observe _ _).mpr
  apply (contextual_strong_congruence ops observe).compatible
  intro i
  apply (project_eq_iff ops observe _ _).mp
  exact (project_representative ops observe (q i)).trans (ha i).symm

theorem quotientOperation_project (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op) (a : Arguments sig X f) :
    quotientOperation ops observe f (fun i => project ops observe (a i)) =
      (ops f a).map (project ops observe) :=
  quotientOperation_representatives ops observe f _ a (fun _ => rfl)

theorem quotientOperation_domain (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op)
    (q : Arguments sig (QuotientState ops observe) f) (a : Arguments sig X f)
    (ha : ∀ i, project ops observe (a i) = q i) :
    quotientOperation ops observe f q = none ↔ ops f a = none := by
  rw [quotientOperation_representatives ops observe f q a ha]
  cases ops f a <;> simp

theorem quotientOperation_result (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (f : sig.Op) (a : Arguments sig X f)
    (z : X (sig.output f)) :
    quotientOperation ops observe f (fun i => project ops observe (a i)) =
      some (project ops observe z) ↔
        ∃ y, ops f a = some y ∧ ContextualEq ops observe y z := by
  rw [quotientOperation_project]
  cases h : ops f a <;> simp [project_eq_iff]

theorem quotientOperation_unique (ops : Operations sig X)
    (observe : (s : S) → X s → A s) (other : Operations sig (QuotientState ops observe))
    (hother : ∀ f a, other f (fun i => project ops observe (a i)) =
      (ops f a).map (project ops observe)) : other = quotientOperation ops observe := by
  funext f q
  let a : Arguments sig X f := fun i => representative ops observe (q i)
  have hq : (fun i => project ops observe (a i)) = q := by
    funext i
    exact project_representative ops observe (q i)
  rw [← hq, hother, quotientOperation_project]

noncomputable def collect {n : Nat} {B : Fin n → Type*}
    (values : (i : Fin n) → Option (B i)) : Option ((i : Fin n) → B i) := by
  classical
  exact if h : ∀ i, ∃ x, values i = some x then
    some (fun i => Classical.choose (h i)) else none

theorem collect_some_iff {n : Nat} {B : Fin n → Type*}
    (values : (i : Fin n) → Option (B i)) (a : (i : Fin n) → B i) :
    collect values = some a ↔ ∀ i, values i = some (a i) := by
  classical
  unfold collect
  split_ifs with h
  · constructor
    · intro ha
      cases ha
      exact fun i => Classical.choose_spec (h i)
    · intro ha
      congr 1
      funext i
      exact Option.some.inj ((Classical.choose_spec (h i)).symm.trans (ha i))
  · constructor
    · intro hbad; cases hbad
    · intro ha
      exact False.elim (h (fun i => ⟨a i, ha i⟩))

inductive GroundTerm (sig : Signature.{u, v} S) (X : S → Type w) :
    S → Type (max u v w)
  | parameter {s : S} (x : X s) : GroundTerm sig X s
  | app (f : sig.Op) (arguments : (i : Fin (sig.arity f)) →
      GroundTerm sig X (sig.input f i)) : GroundTerm sig X (sig.output f)

noncomputable def groundEvaluate (ops : Operations sig X) {s : S}
    (t : GroundTerm sig X s) : Option (X s) :=
  match t with
  | .parameter x => some x
  | .app f arguments =>
    (collect (fun i => groundEvaluate ops (arguments i))).bind (ops f)

theorem ground_undefined_propagates (ops : Operations sig X) (f : sig.Op)
    (arguments : (i : Fin (sig.arity f)) → GroundTerm sig X (sig.input f i))
    (i : Fin (sig.arity f)) (hi : groundEvaluate ops (arguments i) = none) :
    groundEvaluate ops (.app f arguments) = none := by
  simp only [groundEvaluate]
  cases h : collect (fun j => groundEvaluate ops (arguments j)) with
  | none => rfl
  | some a =>
    have hh := (collect_some_iff _ a).mp h i
    rw [hi] at hh
    cases hh

inductive RichContext (sig : Signature.{u, v} S) (X : S → Type w) :
    S → S → Type (max u v w)
  | embedded {s t : S} (c : Context sig X s t) : RichContext sig X s t
  | app {s : S} (f : sig.Op) (i : Fin (sig.arity f))
      (siblings : (j : Fin (sig.arity f)) → GroundTerm sig X (sig.input f j))
      (inner : RichContext sig X s (sig.input f i)) : RichContext sig X s (sig.output f)

section Rich

variable [inh : ∀ s, Nonempty (X s)]

noncomputable def materialize (ops : Operations sig X) (f : sig.Op)
    (i : Fin (sig.arity f))
    (siblings : (j : Fin (sig.arity f)) → GroundTerm sig X (sig.input f j)) :
    Option (Arguments sig X f) := by
  classical
  exact collect (fun j => if j = i then some (Classical.choice (inh (sig.input f j)))
    else groundEvaluate ops (siblings j))

theorem materialize_sibling (ops : Operations sig X) (f : sig.Op)
    (i : Fin (sig.arity f))
    (siblings : (j : Fin (sig.arity f)) → GroundTerm sig X (sig.input f j))
    (a : Arguments sig X f) (h : materialize ops f i siblings = some a)
    (j : Fin (sig.arity f)) (hj : j ≠ i) :
    groundEvaluate ops (siblings j) = some (a j) := by
  classical
  have hh := (collect_some_iff _ a).mp h j
  simpa only [if_neg hj] using hh

theorem undefined_sibling_propagates (ops : Operations sig X) (f : sig.Op)
    (i : Fin (sig.arity f))
    (siblings : (j : Fin (sig.arity f)) → GroundTerm sig X (sig.input f j))
    (j : Fin (sig.arity f)) (hj : j ≠ i)
    (hundef : groundEvaluate ops (siblings j) = none) :
    materialize ops f i siblings = none := by
  cases h : materialize ops f i siblings with
  | none => rfl
  | some a =>
    have hh := materialize_sibling ops f i siblings a h j hj
    rw [hundef] at hh
    cases hh

noncomputable def richEvaluate (ops : Operations sig X) {s t : S}
    (c : RichContext sig X s t) (x : X s) : Option (X t) :=
  match c with
  | .embedded d => evaluate ops d x
  | .app f i siblings inner =>
    (materialize ops f i siblings).bind fun parameters =>
      (richEvaluate ops inner x).bind fun y => ops f (Function.update parameters i y)

noncomputable def normalizeContext (ops : Operations sig X) {s t : S}
    (c : RichContext sig X s t) : Option (Context sig X s t) :=
  match c with
  | .embedded d => some d
  | .app f i siblings inner =>
    (materialize ops f i siblings).bind fun parameters =>
      (normalizeContext ops inner).map fun d => .app f i parameters d

theorem rich_inner_undefined_propagates (ops : Operations sig X) {s : S}
    (f : sig.Op) (i : Fin (sig.arity f))
    (siblings : (j : Fin (sig.arity f)) → GroundTerm sig X (sig.input f j))
    (inner : RichContext sig X s (sig.input f i)) (x : X s)
    (h : richEvaluate ops inner x = none) :
    richEvaluate ops (.app f i siblings inner) x = none := by
  simp only [richEvaluate, h]
  cases materialize ops f i siblings <;> rfl

theorem richEvaluate_normalizes (ops : Operations sig X) {s t : S}
    (c : RichContext sig X s t) (x : X s) :
    richEvaluate ops c x = (normalizeContext ops c).bind (fun d => evaluate ops d x) := by
  induction c with
  | embedded => rfl
  | app f i siblings inner ih =>
    simp only [richEvaluate, normalizeContext]
    cases h : materialize ops f i siblings with
    | none => rfl
    | some parameters =>
      simp only [Option.bind_some]
      rw [ih]
      cases hn : normalizeContext ops inner <;> rfl

def RichContextualEq (ops : Operations sig X) (observe : (s : S) → X s → A s)
    {s : S} (x y : X s) : Prop :=
  ∀ (t : S) (c : RichContext sig X s t),
    (richEvaluate ops c x).map (observe t) = (richEvaluate ops c y).map (observe t)

theorem rich_contextual_iff (ops : Operations sig X)
    (observe : (s : S) → X s → A s) {s : S} (x y : X s) :
    RichContextualEq ops observe x y ↔ ContextualEq ops observe x y := by
  constructor
  · intro h t c
    exact h t (.embedded c)
  · intro h t c
    rw [richEvaluate_normalizes, richEvaluate_normalizes]
    cases hn : normalizeContext ops c with
    | none => rfl
    | some d => exact h t d

theorem rich_contextual_is_greatest (ops : Operations sig X)
    (observe : (s : S) → X s → A s) :
    StrongCongruence ops (fun s => RichContextualEq ops observe (s := s)) ∧
      InObservationKernels observe (fun s => RichContextualEq ops observe (s := s)) ∧
      ∀ R, StrongCongruence ops R → InObservationKernels observe R →
        ∀ s x y, R s x y → RichContextualEq ops observe x y := by
  have heq : (fun s => RichContextualEq ops observe (s := s)) =
      (fun s => ContextualEq ops observe (s := s)) := by
    funext s x y
    exact propext (rich_contextual_iff ops observe x y)
  rw [heq]
  refine ⟨contextual_strong_congruence ops observe,
    fun _ _ _ h => contextual_preserves_observation ops observe h, ?_⟩
  intro R hR ho s x y hxy
  exact (rich_contextual_iff ops observe x y).mpr
    (contextual_maximal ops observe R hR ho s x y hxy)

end Rich

#print axioms compose_identity_right
#print axioms compose_identity_left
#print axioms compose_associative
#print axioms evaluate_compose
#print axioms relatedOption_reflexive
#print axioms relatedOption_transitive
#print axioms relatedOption_observed
#print axioms contextual_equivalence
#print axioms contextual_preserves_observation
#print axioms contextual_evaluate
#print axioms contextual_one_coordinate
#print axioms finite_coordinate_replacement
#print axioms contextual_strong_congruence
#print axioms contextual_operation_domain
#print axioms contextual_operation_results
#print axioms strong_congruence_evaluate
#print axioms contextual_maximal
#print axioms contextual_is_greatest
#print axioms project_eq_iff
#print axioms quotient_has_representative
#print axioms project_representative
#print axioms quotientObserve_project
#print axioms quotientObserve_unique
#print axioms projected_option_eq_iff
#print axioms quotientOperation_representatives
#print axioms quotientOperation_project
#print axioms quotientOperation_domain
#print axioms quotientOperation_result
#print axioms quotientOperation_unique
#print axioms collect_some_iff
#print axioms ground_undefined_propagates
#print axioms materialize_sibling
#print axioms undefined_sibling_propagates
#print axioms rich_inner_undefined_propagates
#print axioms richEvaluate_normalizes
#print axioms rich_contextual_iff
#print axioms rich_contextual_is_greatest

end MSRCongruenciaContextual
