import Init

universe u v w z

namespace MSREquivalencia

structure Contract (M : Type u) (W : M → Type v)
    (J : Type w) (Y : J → Type z) where
  response : (A : M) → W A → (j : J) → Y j
  allowed : (A B : M) → (W A → W B) → Prop
  identity_allowed : ∀ A, allowed A A (fun x => x)
  composition_allowed : ∀ A B C (f : W A → W B) (g : W B → W C),
    allowed A B f → allowed B C g → allowed A C (fun x => g (f x))

variable {M : Type u} {W : M → Type v} {J : Type w} {Y : J → Type z}

def Realizes (E : Contract M W J Y) (A B : M) : Prop :=
  ∃ f : W A → W B, E.allowed A B f ∧
    ∀ x j, E.response B (f x) j = E.response A x j

def Mutual (E : Contract M W J Y) (A B : M) : Prop :=
  Realizes E A B ∧ Realizes E B A

theorem realizes_refl (E : Contract M W J Y) (A : M) : Realizes E A A := by
  exact ⟨fun x => x, E.identity_allowed A, fun _ _ => rfl⟩

theorem realizes_trans (E : Contract M W J Y) {A B C : M}
    (hAB : Realizes E A B) (hBC : Realizes E B C) : Realizes E A C := by
  obtain ⟨f, hf, hqf⟩ := hAB
  obtain ⟨g, hg, hqg⟩ := hBC
  exact ⟨fun x => g (f x), E.composition_allowed A B C f g hf hg,
    fun x j => (hqg (f x) j).trans (hqf x j)⟩

theorem mutual_refl (E : Contract M W J Y) (A : M) : Mutual E A A :=
  ⟨realizes_refl E A, realizes_refl E A⟩

theorem mutual_symm (E : Contract M W J Y) {A B : M}
    (h : Mutual E A B) : Mutual E B A := ⟨h.2, h.1⟩

theorem mutual_trans (E : Contract M W J Y) {A B C : M}
    (hAB : Mutual E A B) (hBC : Mutual E B C) : Mutual E A C :=
  ⟨realizes_trans E hAB.1 hBC.1, realizes_trans E hBC.2 hAB.2⟩

theorem mutual_equivalence (E : Contract M W J Y) : Equivalence (Mutual E) :=
  ⟨mutual_refl E, mutual_symm E, mutual_trans E⟩

theorem transport_representatives (E : Contract M W J Y) {A A' B B' : M}
    (hA : Mutual E A A') (hB : Mutual E B B') :
    Realizes E A B ↔ Realizes E A' B' := by
  constructor
  · intro h
    exact realizes_trans E (realizes_trans E hA.2 h) hB.1
  · intro h
    exact realizes_trans E (realizes_trans E hA.1 h) hB.2

#print axioms realizes_refl
#print axioms realizes_trans
#print axioms mutual_refl
#print axioms mutual_symm
#print axioms mutual_trans
#print axioms mutual_equivalence
#print axioms transport_representatives

end MSREquivalencia
