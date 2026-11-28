/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.OpenClosedSequence
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Sheaves.ExtensionByZero.GlobalSections
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `j_! j^*` only depends on the sheaf away from the closed part

Let `i : Z ⟶ X` be finite-closed and injective, with open complement `U`. The kernel
`j_! j^* H = ker(H ⟶ i_* i^* H)` is functorial in `H` (`jShriekMap`). Its stalks at points of `Z` vanish, and at
points of `U` they are the stalks of `H`. Hence:

* `stalk_kernel_exact`, `stalk_kernel_injective` (generic): stalks of a kernel of sheaves are kernels.
* **`jShriekMap_stalk_bijective`**: if `φ : H ⟶ H'` is bijective on stalks at the points of `U`, then
  `j_! j^* φ` is bijective on all stalks.
* **`isIso_jShriekMap`**: then `j_! j^* H ≅ j_! j^* H'`.

This is the step that lets the `j_!` part of the base dévissage replace the actual `R^q σ_* k` by any sheaf with the
same restriction to the open part, for instance a finite pushforward from a frame cover.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian
 StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section stalk
variable {Y : TopCat.{0}} {H H' : OSh Y} (f : H ⟶ H') (y : Y)

/-- The stalk functor on sheaves of abelian groups. -/
abbrev stalkG : OSh Y ⥤ AddCommGrpCat.{0} :=
  (TopCat.Sheaf.forget AddCommGrpCat.{0} Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y : _)

instance : PreservesFiniteLimits (stalkG y) :=
  inferInstanceAs (PreservesFiniteLimits
    (TopCat.Sheaf.forget AddCommGrpCat.{0} Y ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y))

instance : (stalkG y).PreservesZeroMorphisms :=
  inferInstanceAs ((TopCat.Sheaf.forget AddCommGrpCat.{0} Y ⋙
    TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).PreservesZeroMorphisms)

/-- Stalks of a kernel are kernels. -/
lemma stalk_kernel_exact :
    Function.Exact ((stalkG y).map (kernel.ι f)) ((stalkG y).map f) := by
  have hl := isLimitForkMapOfIsLimit' (stalkG y) (kernel.condition f) (kernelIsKernel f)
  have hS := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk ((stalkG y).map (kernel.ι f)) ((stalkG y).map f)
    (by rw [← Functor.map_comp, kernel.condition, Functor.map_zero])) hl
  exact (ShortComplex.ab_exact_iff_function_exact _).1 hS

/-- The stalk of a kernel inclusion is injective. -/
lemma stalk_kernel_injective : Function.Injective ((stalkG y).map (kernel.ι f)) := by
  have hl := isLimitForkMapOfIsLimit' (stalkG y) (kernel.condition f) (kernelIsKernel f)
  have : Mono ((stalkG y).map (kernel.ι f)) := Fork.IsLimit.mono hl
  exact (AddCommGrpCat.mono_iff_injective _).1 this
end stalk

variable {Z X : TopCat.{0}} (i : Z ⟶ X)

/-- **Functoriality of `j_! j^* = ker(· ⟶ i_* i^* ·)`.** -/
def jShriekMap {H H' : OSh X} (φ : H ⟶ H') : kernel (cUnit i H) ⟶ kernel (cUnit i H') :=
  kernel.map (cUnit i H) (cUnit i H') φ ((oPush i).map ((oPull i).map φ)) ((oAdj i).unit.naturality φ).symm

lemma jShriekMap_ι {H H' : OSh X} (φ : H ⟶ H') :
    jShriekMap i φ ≫ kernel.ι (cUnit i H') = kernel.ι (cUnit i H) ≫ φ :=
  kernel.lift_ι _ _ _

/-- **`j_! j^* φ` is bijective on stalks when `φ` is bijective on the stalks off `Z`.** -/
theorem jShriekMap_stalk_bijective (hi : IsFiniteClosed i) {H H' : OSh X} (φ : H ⟶ H') (y : X)
    (hφ : y ∉ Set.range i → Function.Bijective ((stalkG y).map φ)) :
    Function.Bijective ((stalkG y).map (jShriekMap i φ)) := by
  have hcomm : ∀ t : (stalkG y).obj (kernel (cUnit i H)), (stalkG y).map (kernel.ι (cUnit i H')) ((stalkG y).map (jShriekMap i φ) t) =
      (stalkG y).map φ ((stalkG y).map (kernel.ι (cUnit i H)) t) := fun t => by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      jShriekMap_ι]
  have ha := stalk_kernel_injective (cUnit i H) y
  have ha' := stalk_kernel_injective (cUnit i H') y
  have he := stalk_kernel_exact (cUnit i H) y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    have hz : ∀ {G : OSh X}, ∀ t : (stalkG (i x)).obj (kernel (cUnit i G)), t = 0 := by
      intro G t
      apply stalk_kernel_injective (cUnit i G) (i x)
      refine (stalk_cUnit_injective i G x ?_).trans (map_zero _).symm
      refine Eq.trans ?_ (map_zero _).symm
      change ((stalkG (i x)).map (kernel.ι (cUnit i G)) ≫ (stalkG (i x)).map (cUnit i G)) t = 0
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
      rfl
    exact ⟨fun t₁ t₂ _ => (hz t₁).trans (hz t₂).symm, fun t' => ⟨0, (map_zero _).trans (hz t').symm⟩⟩
  · have : IsEmpty (Fib i y) := ⟨fun x => hy ⟨x.1, x.2⟩⟩
    have hzero : ∀ s, (stalkG y).map (cUnit i H) s = 0 := fun s =>
      ((isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj H) y).eq_of_tgt
        ((stalkG y).map (cUnit i H)) 0).symm ▸ rfl
    have hp := hφ hy
    constructor
    · intro t₁ t₂ h
      apply ha
      apply hp.1
      rw [← hcomm, ← hcomm, h]
    · intro t'
      obtain ⟨s, hs⟩ := hp.2 ((stalkG y).map (kernel.ι (cUnit i H')) t')
      obtain ⟨t, ht⟩ := (he s).1 (hzero s)
      refine ⟨t, ha' ?_⟩
      rw [hcomm, ht, hs]

/-- **`j_! j^* H ≅ j_! j^* H'`** when `φ` is bijective on the stalks off `Z`. -/
theorem isIso_jShriekMap (hi : IsFiniteClosed i) {H H' : OSh X} (φ : H ⟶ H')
    (hφ : ∀ y, y ∉ Set.range i → Function.Bijective ((stalkG y).map φ)) : IsIso (jShriekMap i φ) := by
  have h : ∀ y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (jShriekMap i φ).hom) := fun y =>
    (ConcreteCategory.isIso_iff_bijective _).2 (jShriekMap_stalk_bijective i hi φ y (hφ y))
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    (kernel (cUnit i H) : TopCat.Sheaf _ X) (kernel (cUnit i H') : TopCat.Sheaf _ X) (jShriekMap i φ) h

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
