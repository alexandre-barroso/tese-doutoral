import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Function.Basic

namespace RepresentationalSufficiency

def SameUnder {X Y : Type*} (f : X → Y) (x y : X) : Prop := f x = f y

def KernelRefines {X S W : Type*} (strong : X → S) (weak : X → W) : Prop :=
  ∀ ⦃x y⦄, strong x = strong y → weak x = weak y

theorem kernelRefines_refl {X Y : Type*} (f : X → Y) :
    KernelRefines f f := by
  intro x y h
  exact h

theorem kernelRefines_trans {X A B C : Type*} {f : X → A} {g : X → B}
    {h : X → C} (hfg : KernelRefines f g) (hgh : KernelRefines g h) :
    KernelRefines f h := by
  intro x y hxy
  exact hgh (hfg hxy)

theorem sameUnder_pair_iff {X A B : Type*} (f : X → A) (g : X → B)
    (x y : X) :
    SameUnder (fun z => (f z, g z)) x y ↔
      SameUnder f x y ∧ SameUnder g x y := by
  simp [SameUnder]

theorem pair_kernel_refines_left {X A B : Type*} (f : X → A) (g : X → B) :
    KernelRefines (fun x => (f x, g x)) f := by
  intro x y hxy
  exact congrArg Prod.fst hxy

theorem pair_kernel_refines_right {X A B : Type*} (f : X → A) (g : X → B) :
    KernelRefines (fun x => (f x, g x)) g := by
  intro x y hxy
  exact congrArg Prod.snd hxy

noncomputable def factorOnRange {X S W : Type*} (strong : X → S)
    (weak : X → W) (_h : KernelRefines strong weak) : Set.range strong → W :=
  fun y => weak (Classical.choose y.property)

theorem factorOnRange_apply {X S W : Type*} (strong : X → S)
    (weak : X → W) (h : KernelRefines strong weak) (x : X) :
    factorOnRange strong weak h ⟨strong x, ⟨x, rfl⟩⟩ = weak x := by
  apply h
  exact Classical.choose_spec (show strong x ∈ Set.range strong from ⟨x, rfl⟩)

theorem factor_through_range_iff_kernel_refines {X S W : Type*}
    (strong : X → S) (weak : X → W) :
    (∃ g : Set.range strong → W,
        ∀ x, g ⟨strong x, ⟨x, rfl⟩⟩ = weak x) ↔
      KernelRefines strong weak := by
  constructor
  · rintro ⟨g, hg⟩ x y hxy
    calc
      weak x = g ⟨strong x, ⟨x, rfl⟩⟩ := (hg x).symm
      _ = g ⟨strong y, ⟨y, rfl⟩⟩ := by
        congr
      _ = weak y := hg y
  · intro h
    exact ⟨factorOnRange strong weak h, factorOnRange_apply strong weak h⟩

theorem factorization_implies_kernel_refines {X S W : Type*}
    (strong : X → S) (weak : X → W) (g : S → W)
    (hfactor : weak = g ∘ strong) : KernelRefines strong weak := by
  intro x y hxy
  rw [hfactor]
  exact congrArg g hxy

theorem deterministic_suffix_cannot_recover {X S O : Type*}
    (reduce : X → S) (suffix : S → O) {x y : X}
    (hcollision : reduce x = reduce y) :
    suffix (reduce x) = suffix (reduce y) := by
  exact congrArg suffix hcollision

end RepresentationalSufficiency

#print axioms RepresentationalSufficiency.factor_through_range_iff_kernel_refines
#print axioms RepresentationalSufficiency.deterministic_suffix_cannot_recover
