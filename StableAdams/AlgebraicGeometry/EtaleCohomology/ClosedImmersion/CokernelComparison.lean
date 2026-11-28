/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.DirectImage.EtaleRestriction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Vanishing of `i_* G` over an étale scheme disjoint from `Z`

Let `j : U ⟶ X` be an étale morphism (for instance an open immersion) and `i : Z ⟶ X` a morphism
with `U ×_X Z = ∅` (for instance the closed complement). Then:

* `bot_mem_smallEtaleTopology_of_isEmpty`, `isZero_sheaf_obj_of_isEmpty`: an abelian étale sheaf
  vanishes on the empty scheme;
* **`isZero_restrict_directImage`**: `j^* i_* G = 0`;
* **`isZero_stalk_directImage_of_lift`**: `(i_* G)_{j∘ū} = 0` at every geometric point of `U`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

/-- The empty sieve covers an empty étale scheme. -/
lemma bot_mem_smallEtaleTopology_of_isEmpty {S : Scheme.{u}} (W : S.Etale) (hW : IsEmpty W.left) :
    (⊥ : Sieve W) ∈ S.smallEtaleTopology W := by
  have h : Sieve.ofArrows (X := W) (fun _ : PEmpty.{1} => W) (fun e => e.elim) = (⊥ : Sieve W) := by
    apply le_bot_iff.1
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨e⟩
    exact e.elim
  rw [← h, Scheme.ofArrows_mem_smallEtaleTopology_iff]
  ext x
  exact isEmptyElim x

/-- **Abelian étale sheaves vanish on the empty scheme.** -/
lemma isZero_sheaf_obj_of_isEmpty {S : Scheme.{u}} (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u})
    (W : S.Etale) (hW : IsEmpty W.left) : IsZero (G.obj.obj (op W)) :=
  (Sheaf.isTerminalOfBotCover G W (bot_mem_smallEtaleTopology_of_isEmpty W hW)).isZero

variable {U X Z : Scheme.{u}} (j : U ⟶ X) [Etale j] (i : Z ⟶ X)
  (hUZ : IsEmpty ((Limits.pullback j i : Scheme.{u}) : Type u))

include hUZ in
/-- **`j^* i_* G = 0` when `U ×_X Z = ∅`.** -/
theorem isZero_restrict_directImage (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    IsZero ((restrict j AddCommGrpCat.{u}).obj ((directImage i AddCommGrpCat.{u}).obj G)) := by
  have hV : ∀ V : U.Etale,
      IsZero (((restrict j AddCommGrpCat.{u}).obj
        ((directImage i AddCommGrpCat.{u}).obj G)).obj.obj (op V)) := fun V => by
    have e : (V.hom ≫ j) ≫ 𝟙 X = V.hom ≫ j := Category.comp_id _
    have he : IsEmpty ((etPull i).obj ((etMap j).obj V)).left :=
      ⟨fun x => hUZ.elim (pullback.map (V.hom ≫ j) i j i V.hom (𝟙 Z) (𝟙 X) e
        (by rw [Category.comp_id, Category.id_comp]) x)⟩
    exact isZero_sheaf_obj_of_isEmpty G _ he
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext V : 2
  exact (hV V.unop).eq_of_tgt _ _

variable [Mono j]

omit [Mono j] in
include hUZ in
/-- **`i_* G` has zero stalks at the points of `U`.** -/
theorem isZero_stalk_directImage_of_lift {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ub : Spec (.of Ω) ⟶ U) (G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}) :
    IsZero ((X.pointSmallEtale (ub ≫ j)).sheafFiber.obj ((directImage i AddCommGrpCat.{u}).obj G)) :=
  (Functor.map_isZero (U.pointSmallEtale ub).sheafFiber
    (isZero_restrict_directImage j i hUZ G)).of_iso
      ((restrictStalkIso j AddCommGrpCat.{u} ub).app _)

end Constructible

end StableAdams.EtaleHomotopyType
