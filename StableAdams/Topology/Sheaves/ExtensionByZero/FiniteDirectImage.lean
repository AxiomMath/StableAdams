/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.Stalk
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ClosedPreimage
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
public import StableAdams.Topology.Sheaves.ExtensionByZero.GlobalSections
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.Recursion
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison of `j_! j^*` with a finite pushforward

Let `i : Z ⟶ X` be finite-closed, with open complement `U`, and let `π : W ⟶ X` be finite-closed. Put
`Z' = π⁻¹ Z`, with a finite-closed `i' : Z' ⟶ W` whose image is `π⁻¹(range i)`. This file builds the actual
comparison morphisms used to move a `j_!`-class to a finite pushforward.

* `hom_eq_zero_of_stalk` (generic): a morphism of sheaves with zero stalk maps is zero.
* `stalk_jShriek_eq_zero`, `stalk_kernel_ι_bijective_off`: the stalks of `j_! j^* H` vanish along `Z` and are the
  stalks of `H` off `Z`.
* `jShriekMap_stalk_injective`, **`mono_jShriekMap`**: `j_! j^* φ` is a monomorphism when `φ` is injective on the
  stalks off `Z`.
* `stalk_unit_injective`: the unit `H ⟶ π_* π^* H` is injective on the stalks at points of `range π`.
* **`jShriekPush`**, **`isIso_jShriekPush`**: the canonical morphism `π_*(j'_! j'^* G) ⟶ j_! j^* (π_* G)`, the lift of
  `π_*` of the inclusion, is an isomorphism.
* **`jShriekUnit`**, **`mono_jShriekUnit`**: the actual comparison
  `j_! j^* H ⟶ j_! j^*(π_* π^* H) ≅ π_*(j'_! j'^*(π^* H))`, a monomorphism when `U ⊆ range π`.
* `preIncl_range`, **`mono_jShriekUnit_closed`**: the instance for a closed subset `S ⊆ X` and its preimage
  `π⁻¹ S ⊆ W` (`preIncl`).
* `pullTop_remainder` (generic): for a short exact sequence `0 ⟶ A ⟶ B ⟶ C ⟶ 0`, a class of `A` whose image in `B`
  dies along `h` becomes, along `h`, the connecting image of a class of `h^* C` of one degree lower.

The comparison is injective but not bijective off `Z`: at `y ∈ U` the stalk of `π_* π^* H` is the product of copies of
`H_y` over the fibre. Its cokernel is again of the form `j_! j^*`, which is the input of the degree recursion ending at
`H⁰`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian StableAdams.AlgebraicPermutativeCategories
 StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **A morphism of sheaves with zero stalk maps is zero.** -/
theorem hom_eq_zero_of_stalk {Y : TopCat.{0}} {A B : OSh Y} (f : A ⟶ B)
    (hf : ∀ y : Y, ∀ t, (stalkG y).map f t = 0) : f = 0 := by
  apply Sheaf.hom_ext
  ext U s
  apply TopCat.Presheaf.section_ext (B : TopCat.Sheaf AddCommGrpCat.{0} Y) U.unop
  intro y hy
  have h1 := TopCat.Presheaf.stalkFunctor_map_germ_apply U.unop y hy f.hom s
  refine h1.symm.trans ?_
  refine (hf y _).trans ?_
  exact (map_zero _).symm

variable {Z X : TopCat.{0}} (i : Z ⟶ X)

/-- **The stalks of `j_! j^* H` vanish along `Z`.** -/
theorem stalk_jShriek_eq_zero (G : OSh X) (x : Z) (t : (stalkG (i x)).obj (kernel (cUnit i G))) : t = 0 := by
  apply stalk_kernel_injective (cUnit i G) (i x)
  refine (stalk_cUnit_injective i G x ?_).trans (map_zero _).symm
  refine Eq.trans ?_ (map_zero _).symm
  change ((stalkG (i x)).map (kernel.ι (cUnit i G)) ≫ (stalkG (i x)).map (cUnit i G)) t = 0
  rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
  rfl

/-- **Off `Z`, the stalks of `j_! j^* H` are the stalks of `H`.** -/
theorem stalk_kernel_ι_bijective_off (hi : IsFiniteClosed i) (G : OSh X) (y : X) (hy : y ∉ Set.range i) :
    Function.Bijective ((stalkG y).map (kernel.ι (cUnit i G))) := by
  refine ⟨stalk_kernel_injective (cUnit i G) y, fun s => ?_⟩
  have : IsEmpty (Fib i y) := ⟨fun x => hy ⟨x.1, x.2⟩⟩
  have hzero : (stalkG y).map (cUnit i G) s = 0 :=
    ((isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj G) y).eq_of_tgt
      ((stalkG y).map (cUnit i G)) 0).symm ▸ rfl
  exact (stalk_kernel_exact (cUnit i G) y s).1 hzero

/-- **`j_! j^* φ` is injective on stalks when `φ` is injective on the stalks off `Z`.** -/
theorem jShriekMap_stalk_injective {H H' : OSh X} (φ : H ⟶ H') (y : X)
    (hφ : y ∉ Set.range i → Function.Injective ((stalkG y).map φ)) :
    Function.Injective ((stalkG y).map (jShriekMap i φ)) := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    intro t₁ t₂ _
    exact (stalk_jShriek_eq_zero i H x t₁).trans (stalk_jShriek_eq_zero i H x t₂).symm
  · intro t₁ t₂ h
    apply stalk_kernel_injective (cUnit i H) y
    apply hφ hy
    have hcomm : ∀ t : (stalkG y).obj (kernel (cUnit i H)),
        (stalkG y).map (kernel.ι (cUnit i H')) ((stalkG y).map (jShriekMap i φ) t) =
          (stalkG y).map φ ((stalkG y).map (kernel.ι (cUnit i H)) t) := fun t => by
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
        jShriekMap_ι]
    rw [← hcomm, ← hcomm, h]

/-- **`j_! j^* φ` is a monomorphism when `φ` is injective on the stalks off `Z`.** -/
theorem mono_jShriekMap {H H' : OSh X} (φ : H ⟶ H')
    (hφ : ∀ y, y ∉ Set.range i → Function.Injective ((stalkG y).map φ)) : Mono (jShriekMap i φ) := by
  have h : ∀ y, Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (jShriekMap i φ).hom) := fun y =>
    (AddCommGrpCat.mono_iff_injective _).2 (jShriekMap_stalk_injective i φ y (hφ y))
  exact @TopCat.Presheaf.mono_of_stalk_mono _ _ _ _ _ _ _ _ _ _ _ _
    (kernel (cUnit i H) : TopCat.Sheaf _ X) (kernel (cUnit i H') : TopCat.Sheaf _ X) (jShriekMap i φ) h

variable {W : TopCat.{0}} (π : W ⟶ X)

/-- **The unit `H ⟶ π_* π^* H` is injective on the stalks at points of `range π`.** -/
theorem stalk_unit_injective (H : OSh X) (w : W) :
    Function.Injective ((stalkG (π w)).map (cUnit π H)) := by
  have h := isIso_uStalkTop π H w
  have hm : Mono ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (π w)).map (cUnit π H).hom) :=
    @mono_of_mono _ _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ h)
  exact (AddCommGrpCat.mono_iff_injective _).1 hm

variable {Z' : TopCat.{0}} (i' : Z' ⟶ W)

/-- **The stalks of `π_*(j'_! j'^* G)` vanish along `Z`.** -/
theorem stalk_push_jShriek_eq_zero (hπ : IsFiniteClosed π) (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i)
    (G : OSh W) (y : X) (hy : y ∈ Set.range i) (t : (stalkG y).obj ((oPush π).obj (kernel (cUnit i' G)))) :
    t = 0 := by
  apply stalkProd_injective π (kernel (cUnit i' G)) y hπ.isClosedMap
  refine Eq.trans ?_ (map_zero _).symm
  apply (Concrete.productEquiv _).injective
  funext ⟨w, hw⟩
  obtain ⟨x, hx⟩ := (hrange w).2 (hw ▸ hy)
  subst hx
  exact (stalk_jShriek_eq_zero i' G x _).trans (stalk_jShriek_eq_zero i' G x _).symm

/-- `π_*` of the inclusion `j'_! j'^* G ⟶ G` composed with the unit of `i` vanishes. -/
theorem jShriekPush_w (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π)
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (G : OSh W) :
    (oPush π).map (kernel.ι (cUnit i' G)) ≫ cUnit i ((oPush π).obj G) = 0 := by
  apply hom_eq_zero_of_stalk
  intro y t
  rw [Functor.map_comp, ConcreteCategory.comp_apply]
  by_cases hy : y ∈ Set.range i
  · rw [stalk_push_jShriek_eq_zero i π i' hπ hrange G y hy t, map_zero, map_zero]
  · have : IsEmpty (Fib i y) := ⟨fun x => hy ⟨x.1, x.2⟩⟩
    exact ((isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj ((oPush π).obj G)) y).eq_of_tgt
      ((stalkG y).map (cUnit i ((oPush π).obj G))) 0).symm ▸ rfl

/-- **The comparison** `π_*(j'_! j'^* G) ⟶ j_! j^*(π_* G)`. -/
def jShriekPush (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π)
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (G : OSh W) :
    (oPush π).obj (kernel (cUnit i' G)) ⟶ kernel (cUnit i ((oPush π).obj G)) :=
  kernel.lift _ ((oPush π).map (kernel.ι (cUnit i' G))) (jShriekPush_w i π i' hi hπ hrange G)

lemma jShriekPush_ι (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π)
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (G : OSh W) :
    jShriekPush i π i' hi hπ hrange G ≫ kernel.ι (cUnit i ((oPush π).obj G)) =
      (oPush π).map (kernel.ι (cUnit i' G)) :=
  kernel.lift_ι _ _ _

/-- **`π_*(j'_! j'^* G) ⟶ j_! j^*(π_* G)` is bijective on stalks.** -/
theorem jShriekPush_stalk_bijective (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π) (hi' : IsFiniteClosed i')
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (G : OSh W) (y : X) :
    Function.Bijective ((stalkG y).map (jShriekPush i π i' hi hπ hrange G)) := by
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    exact ⟨fun t₁ t₂ _ => (stalk_push_jShriek_eq_zero i π i' hπ hrange G _ ⟨x, rfl⟩ t₁).trans
        (stalk_push_jShriek_eq_zero i π i' hπ hrange G _ ⟨x, rfl⟩ t₂).symm,
      fun t' => ⟨0, (map_zero _).trans (stalk_jShriek_eq_zero i _ x t').symm⟩⟩
  · have hι := stalk_kernel_ι_bijective_off i hi ((oPush π).obj G) y hy
    have hp : Function.Bijective ((stalkG y).map ((oPush π).map (kernel.ι (cUnit i' G)))) :=
      push_stalk_bijective_of_fibre π hπ (kernel.ι (cUnit i' G)) y fun w hw =>
        stalk_kernel_ι_bijective_off i' hi' G w fun h => hy (hw ▸ (hrange w).1 h)
    rw [← jShriekPush_ι i π i' hi hπ hrange G, Functor.map_comp] at hp
    exact (Function.Bijective.of_comp_iff' hι _).1 hp

/-- **`π_*(j'_! j'^* G) ≅ j_! j^*(π_* G)`.** -/
theorem isIso_jShriekPush (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π) (hi' : IsFiniteClosed i')
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (G : OSh W) :
    IsIso (jShriekPush i π i' hi hπ hrange G) := by
  have h : ∀ y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      (jShriekPush i π i' hi hπ hrange G).hom) := fun y =>
    (ConcreteCategory.isIso_iff_bijective _).2 (jShriekPush_stalk_bijective i π i' hi hπ hi' hrange G y)
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    ((oPush π).obj (kernel (cUnit i' G)) : TopCat.Sheaf _ X) (kernel (cUnit i ((oPush π).obj G)) : TopCat.Sheaf _ X)
    (jShriekPush i π i' hi hπ hrange G) h

/-- **The actual comparison** `j_! j^* H ⟶ j_! j^*(π_* π^* H) ≅ π_*(j'_! j'^*(π^* H))`, built from the unit of
`π^* ⊣ π_*`. -/
def jShriekUnit (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π) (hi' : IsFiniteClosed i')
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (H : OSh X) :
    kernel (cUnit i H) ⟶ (oPush π).obj (kernel (cUnit i' ((oPull π).obj H))) :=
  haveI := isIso_jShriekPush i π i' hi hπ hi' hrange ((oPull π).obj H)
  jShriekMap i (cUnit π H) ≫ inv (jShriekPush i π i' hi hπ hrange ((oPull π).obj H))

/-- **The comparison is a monomorphism when `π` is surjective onto the complement of `Z`.** -/
theorem mono_jShriekUnit (hi : IsFiniteClosed i) (hπ : IsFiniteClosed π) (hi' : IsFiniteClosed i')
    (hrange : ∀ w, w ∈ Set.range i' ↔ π w ∈ Set.range i) (hsurj : ∀ y, y ∉ Set.range i → y ∈ Set.range π)
    (H : OSh X) : Mono (jShriekUnit i π i' hi hπ hi' hrange H) := by
  have := isIso_jShriekPush i π i' hi hπ hi' hrange ((oPull π).obj H)
  have : Mono (jShriekMap i (cUnit π H)) := mono_jShriekMap i (cUnit π H) fun y hy => by
    obtain ⟨w, rfl⟩ := hsurj y hy
    exact stalk_unit_injective π H w
  unfold jShriekUnit
  infer_instance

/-- **The degree recursion along a monomorphism.** For `0 ⟶ A ⟶ B ⟶ C ⟶ 0` short exact, a class of `A` whose image
in `B` dies along `h` becomes, along `h`, the connecting image of a class of `h^* C` of one degree lower. -/
theorem pullTop_remainder {Y Y'' : TopCat.{0}} {S : ShortComplex (OSh Y)} (hS : S.ShortExact) {n : ℕ}
    (e : Ext.{0} (topFree Y) S.X₁ (n + 1)) (h : Y'' ⟶ Y)
    (he : pullTop h (e.comp (Ext.mk₀ S.f) (add_zero _)) = 0) :
    ∃ b : Ext.{0} (topFree Y'') ((oPull h).obj S.X₃) n,
      b.comp (hS.map_of_exact (oPull h)).extClass rfl = pullTop h e := by
  rw [pullTop_comp_mk₀] at he
  exact Ext.covariant_sequence_exact₁ _ (hS.map_of_exact (oPull h)) (pullTop h e) he rfl

section closedSet

variable {X W : TopCat.{0}} {S : Set X} (hS : IsClosed S) (π : W ⟶ X) (hπ : IsFiniteClosed π)

/-- The preimage of `S` is exactly the range of the preimage inclusion. -/
lemma preIncl_range (w : W) :
    w ∈ Set.range (preIncl S π) ↔ π w ∈ Set.range (zIncl (Bs := X) S) := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨⟨π z.1, z.2⟩, rfl⟩
  · rintro ⟨z, hz⟩
    have hw : π w ∈ S := hz ▸ z.2
    exact ⟨⟨w, hw⟩, rfl⟩

include hS hπ in
/-- **The comparison for a closed subset** `S` and its preimage `π⁻¹ S`:
`j_! j^* H ⟶ π_*(j'_! j'^*(π^* H))`. It is a monomorphism when `π` hits every point off `S`. -/
theorem mono_jShriekUnit_closed (hsurj : ∀ y, y ∉ S → y ∈ Set.range π) (H : OSh X) :
    Mono (jShriekUnit (zIncl (Bs := X) S) π (preIncl S π)
      (isFiniteClosed_of_isClosedEmbedding hS.isClosedEmbedding_subtypeVal) hπ
      (isFiniteClosed_of_isClosedEmbedding (hS.preimage π.hom.continuous).isClosedEmbedding_subtypeVal)
      (preIncl_range π) H) :=
  mono_jShriekUnit _ π _ _ hπ _ _ (fun y hy => hsurj y fun h =>
    hy (show y ∈ Set.range (zIncl (Bs := X) S) from ⟨⟨y, h⟩, rfl⟩)) H

end closedSet

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
