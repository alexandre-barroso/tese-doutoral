import Init

universe u v w z

namespace MSRRealizacao

def Meets {S : Type u} {B : S → Type v} {I : S → Type w}
    {Y : (s : S) → I s → Type z}
    (q : (s : S) → B s → (i : I s) → Y s i)
    (o : (s : S) → (i : I s) → Y s i → Prop)
    (policy : (s : S) → B s) : Prop :=
  ∀ s i, o s i (q s (policy s) i)

def Realizable {S : Type u} {B : S → Type v} {I : S → Type w}
    {Y : (s : S) → I s → Type z}
    (allowed : ((s : S) → B s) → Prop)
    (q : (s : S) → B s → (i : I s) → Y s i)
    (o : (s : S) → (i : I s) → Y s i → Prop) : Prop :=
  ∃ policy, allowed policy ∧ Meets q o policy

theorem weaken_obligations {S : Type u} {B : S → Type v} {I : S → Type w}
    {Y : (s : S) → I s → Type z}
    (allowed : ((s : S) → B s) → Prop)
    (q : (s : S) → B s → (i : I s) → Y s i)
    (strong weak : (s : S) → (i : I s) → Y s i → Prop)
    (imp : ∀ s i y, strong s i y → weak s i y)
    (h : Realizable allowed q strong) : Realizable allowed q weak := by
  obtain ⟨p, hp, ho⟩ := h
  exact ⟨p, hp, fun s i => imp s i _ (ho s i)⟩

theorem enlarge_policies {S : Type u} {B : S → Type v} {I : S → Type w}
    {Y : (s : S) → I s → Type z}
    (small large : ((s : S) → B s) → Prop)
    (q : (s : S) → B s → (i : I s) → Y s i)
    (o : (s : S) → (i : I s) → Y s i → Prop)
    (inc : ∀ p, small p → large p)
    (h : Realizable small q o) : Realizable large q o := by
  obtain ⟨p, hp, ho⟩ := h
  exact ⟨p, inc p hp, ho⟩

theorem target_mode {B : Type u} {I : Type v} {Y : I → Type w}
    (allowed : B → Prop) (q : B → (i : I) → Y i)
    (o : (i : I) → Y i → Prop) :
    Realizable (S := Unit) (B := fun _ => B) (I := fun _ => I)
      (Y := fun _ i => Y i) (fun p => allowed (p ()))
      (fun _ b i => q b i) (fun _ i y => o i y)
      ↔ ∃ b, allowed b ∧ ∀ i, o i (q b i) := by
  constructor
  · intro h
    obtain ⟨p, hp, ho⟩ := h
    exact ⟨p (), hp, ho ()⟩
  · intro h
    obtain ⟨b, hb, ho⟩ := h
    exact ⟨fun _ => b, hb, fun _ => ho⟩

theorem family_mode {S : Type u} {B : S → Type v} {I : S → Type w}
    {Y : (s : S) → I s → Type z}
    (allowed : ((s : S) → B s) → Prop)
    (q : (s : S) → B s → (i : I s) → Y s i)
    (source : (s : S) → (i : I s) → Y s i) :
    Realizable allowed q (fun s i y => y = source s i)
      ↔ ∃ p, allowed p ∧ ∀ s i, q s (p s) i = source s i := Iff.rfl

theorem unrestricted_choice {S : Type u} {B : S → Type v}
    (good : (s : S) → B s → Prop)
    (h : ∀ s, ∃ b, good s b) : ∃ p : (s : S) → B s, ∀ s, good s (p s) := by
  exact ⟨fun s => Classical.choose (h s), fun s => Classical.choose_spec (h s)⟩

theorem conservative_transport {S : Type u} {B : S → Type v}
    {D : S → Type w} {I : S → Type z} {Y : (s : S) → I s → Type}
    (tB : ((s : S) → B s) → Prop) (tD : ((s : S) → D s) → Prop)
    (qB : (s : S) → B s → (i : I s) → Y s i)
    (qD : (s : S) → D s → (i : I s) → Y s i)
    (o : (s : S) → (i : I s) → Y s i → Prop)
    (embed : ((s : S) → B s) → ((s : S) → D s))
    (admissible : ∀ p, tB p → tD (embed p))
    (preserved : ∀ p, tB p → ∀ s i, qD s (embed p s) i = qB s (p s) i)
    (h : Realizable tB qB o) : Realizable tD qD o := by
  obtain ⟨p, hp, ho⟩ := h
  refine ⟨embed p, admissible p hp, ?_⟩
  intro s i
  rw [preserved p hp s i]
  exact ho s i

theorem compose {A : Type u} {B : Type v} {C : Type w}
    (tAB : (A → B) → Prop) (tBC : (B → C) → Prop) (tAC : (A → C) → Prop)
    (rAB : A → B → Prop) (rBC : B → C → Prop) (rAC : A → C → Prop)
    (closed : ∀ f g, tAB f → tBC g → tAC (fun a => g (f a)))
    (compatible : ∀ a b c, rAB a b → rBC b c → rAC a c)
    (hAB : ∃ f, tAB f ∧ ∀ a, rAB a (f a))
    (hBC : ∃ g, tBC g ∧ ∀ b, rBC b (g b)) :
    ∃ h, tAC h ∧ ∀ a, rAC a (h a) := by
  obtain ⟨f, hf, hr⟩ := hAB
  obtain ⟨g, hg, hs⟩ := hBC
  exact ⟨fun a => g (f a), closed f g hf hg,
    fun a => compatible a (f a) (g (f a)) (hr a) (hs (f a))⟩

theorem insensitive_cut {B : Type u} {X : Type v}
    (pi : B → X) (admissible remaining absent : B → Prop) (controls : X → Prop) :
    (∃ b, admissible b ∧ remaining b ∧ absent b ∧ controls (pi b)) ↔
    ∃ x, controls x ∧ ∃ b, admissible b ∧ remaining b ∧ absent b ∧ pi b = x := by
  constructor
  · intro h
    obtain ⟨b, ha, hr, hz, hd⟩ := h
    exact ⟨pi b, hd, b, ha, hr, hz, rfl⟩
  · intro h
    obtain ⟨x, hd, b, ha, hr, hz, he⟩ := h
    refine ⟨b, ha, hr, hz, ?_⟩
    rw [he]
    exact hd

theorem insensitive_section {B : Type u} {X : Type v}
    (pi : B → X) (sectionMap : X → B) (admissible absent : B → Prop)
    (controls : X → Prop)
    (sectionLaw : ∀ x, pi (sectionMap x) = x)
    (admissibleSection : ∀ x, admissible (sectionMap x))
    (absentSection : ∀ x, absent (sectionMap x))
    (h : ∃ b, admissible b ∧ controls (pi b)) :
    ∃ b, admissible b ∧ absent b ∧ controls (pi b) := by
  obtain ⟨b, _, hd⟩ := h
  refine ⟨sectionMap (pi b), admissibleSection _, absentSection _, ?_⟩
  rw [sectionLaw]
  exact hd

theorem no_common_bit : ¬ ∃ b : Bool, ∀ s : Bool, b = s := by
  intro h
  obtain ⟨b, hb⟩ := h
  have bad : false = true := (hb false).symm.trans (hb true)
  cases bad

theorem pointwise_bits : ∀ s : Bool, ∃ b : Bool, b = s := by
  intro s
  exact ⟨s, rfl⟩

def Active (x g : Bool) : Prop := x = true ∨ g = true

theorem joint_resource (x g : Bool) (control : x = false) (h : Active x g) :
    g = true := by
  cases h with
  | inl hx =>
    have bad : false = true := control.symm.trans hx
    cases bad
  | inr hg => exact hg

theorem joint_nonempty : ∃ x g : Bool, x = false ∧ Active x g :=
  ⟨false, true, rfl, Or.inr rfl⟩

theorem control_without_resource : ∃ x : Bool, x = false ∧ false = false :=
  ⟨false, rfl, rfl⟩

theorem active_without_resource : ∃ x : Bool, Active x false :=
  ⟨true, Or.inl rfl⟩

theorem information_without_constant_reader :
    (∀ s : Bool, s = s) ∧ ¬ ∃ b : Bool, ∀ s : Bool, b = s :=
  ⟨fun _ => rfl, no_common_bit⟩

#print axioms weaken_obligations
#print axioms enlarge_policies
#print axioms target_mode
#print axioms family_mode
#print axioms unrestricted_choice
#print axioms conservative_transport
#print axioms compose
#print axioms insensitive_cut
#print axioms insensitive_section
#print axioms no_common_bit
#print axioms pointwise_bits
#print axioms joint_resource
#print axioms joint_nonempty
#print axioms control_without_resource
#print axioms active_without_resource
#print axioms information_without_constant_reader

end MSRRealizacao
