/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.OpenClosedSequence
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Germ
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
import StableAdams.Topology.Sheaves.ExtensionByZero.Stalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classes on a clopen subset extend

* **`isIso_stalk_cUnit`**: for `i` injective and finite-closed, the unit `F ⟶ i_* i^* F` is an isomorphism on stalks
  at the points of the range (stalk computations and `uStalkTop`).
* `clopenSplit`, **`isIso_clopenSplit`**: for a clopen `U ⊆ X` with inclusions `i : U → X`, `j : Uᶜ → X`, the map
  `H ⟶ i_* i^* H ⊞ j_* j^* H` of units is an isomorphism (stalkwise: one summand vanishes, the other unit is an
  isomorphism; `isIso_map_fst_of_isZero`, `isIso_map_snd_of_isZero`).
* **`exists_ext_of_clopen`**: every class on `U` with coefficients `i^* H` is the restriction `pullTop i` of a global
  class with coefficients `H` (the unit of `i` splits; `anExtEquiv_unit`).

This is used for the clopen pieces `AffPt((N ⊗ B) ⧸ (1 - ε)) ⊆ AffPt(N ⊗ B)`: classes there
extend to the whole base change, where finite base change and the base-dimension induction apply.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section unitStalk

variable {Z Y : TopCat.{0}} (i : Z ⟶ Y) (hi : IsFiniteClosed i) (hinj : Function.Injective i)

include hi hinj in
/-- **At points of the range, the unit `F ⟶ i_* i^* F` of an injective finite-closed map is an isomorphism on
stalks.** -/
theorem isIso_stalk_cUnit (F : OSh Y) (x : Z) :
    IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).map (cUnit i F).hom) := by
  let s := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).map (cUnit i F).hom
  let sp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).obj ((oPush i).obj ((oPull i).obj F)).obj ⟶
      TopCat.Presheaf.stalk ((oPull i).obj F).obj x :=
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i ((oPull i).obj F).obj x
  have hsp : sp = (stalkProdIso i hi ((oPull i).obj F) (i x)).hom ≫ Pi.π _ (⟨x, rfl⟩ : Fib i (i x)) := by
    refine TopCat.Presheaf.stalk_hom_ext _ fun U hU => ?_
    have h1 := TopCat.Presheaf.stalkPushforward_germ AddCommGrpCat.{0} i ((oPull i).obj F).obj U x hU
    have h2 := germ_stalkProdIso_π i hi ((oPull i).obj F) (i x) U hU ⟨x, rfl⟩
    exact h1.trans h2.symm
  have hU : ∀ a : Fib i (i x), a = ⟨x, rfl⟩ := fun a => Subtype.ext (hinj a.2)
  have hπ : Mono (Pi.π (fun a : Fib i (i x) => TopCat.Presheaf.stalk ((oPull i).obj F).obj a.1) ⟨x, rfl⟩) :=
    ⟨fun g h e => Pi.hom_ext _ _ fun a => by rw [hU a]; exact e⟩
  have hmono : Mono sp := by
    rw [hsp]
    exact @mono_comp _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ (Iso.isIso_hom _)) _ hπ
  have hiso : IsIso (s ≫ sp) := isIso_uStalkTop i F x
  have hspe : IsSplitEpi sp := IsSplitEpi.mk' ⟨inv (s ≫ sp) ≫ s, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsIso sp := isIso_of_mono_of_isSplitEpi sp
  exact IsIso.of_isIso_comp_right s sp

end unitStalk

section clopen

variable {X : TopCat.{0}} (U : Set X) (hU : IsClopen U)

include hU in
/-- The inclusion of a clopen set is finite-closed. -/
lemma isFiniteClosed_zIncl_clopen : IsFiniteClosed (zIncl (Bs := X) U) :=
  isFiniteClosed_of_isClosedEmbedding hU.isClosed.isClosedEmbedding_subtypeVal

include hU in
/-- The inclusion of the complement of a clopen set is finite-closed. -/
lemma isFiniteClosed_zIncl_clopen_compl : IsFiniteClosed (zIncl (Bs := X) Uᶜ) :=
  isFiniteClosed_of_isClosedEmbedding hU.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal

/-- The splitting map `H ⟶ i_* i^* H ⊞ j_* j^* H` for a clopen `U` and its complement. -/
def clopenSplit (H : OSh X) :
    H ⟶ (oPush (zIncl (Bs := X) U)).obj ((oPull (zIncl (Bs := X) U)).obj H) ⊞
      (oPush (zIncl (Bs := X) Uᶜ)).obj ((oPull (zIncl (Bs := X) Uᶜ)).obj H) :=
  biprod.lift (cUnit _ H) (cUnit _ H)

/-- An additive functor sends `biprod.fst` to an isomorphism when it kills the second summand. -/
lemma isIso_map_fst_of_isZero {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive] {A B : C} (hB : IsZero (F.obj B)) :
    IsIso (F.map (biprod.fst : A ⊞ B ⟶ A)) := by
  refine ⟨⟨F.map biprod.inl, ?_, ?_⟩⟩
  · rw [← F.map_comp]
    have h : (biprod.fst : A ⊞ B ⟶ A) ≫ biprod.inl = 𝟙 _ - biprod.snd ≫ biprod.inr := by
      rw [← biprod.total]; abel
    rw [h, F.map_sub, F.map_comp, CategoryTheory.Functor.map_id]
    rw [show F.map (biprod.snd : A ⊞ B ⟶ B) ≫ F.map biprod.inr = 0 from by
      rw [show F.map (biprod.snd : A ⊞ B ⟶ B) = 0 from hB.eq_of_tgt _ _, zero_comp], sub_zero]
  · rw [← F.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]

/-- An additive functor sends `biprod.snd` to an isomorphism when it kills the first summand. -/
lemma isIso_map_snd_of_isZero {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    [HasBinaryBiproducts C] (F : C ⥤ D) [F.Additive] {A B : C} (hA : IsZero (F.obj A)) :
    IsIso (F.map (biprod.snd : A ⊞ B ⟶ B)) := by
  refine ⟨⟨F.map biprod.inr, ?_, ?_⟩⟩
  · rw [← F.map_comp]
    have h : (biprod.snd : A ⊞ B ⟶ B) ≫ biprod.inr = 𝟙 _ - biprod.fst ≫ biprod.inl := by
      rw [← biprod.total]; abel
    rw [h, F.map_sub, F.map_comp, CategoryTheory.Functor.map_id]
    rw [show F.map (biprod.fst : A ⊞ B ⟶ A) ≫ F.map biprod.inl = 0 from by
      rw [show F.map (biprod.fst : A ⊞ B ⟶ A) = 0 from hA.eq_of_tgt _ _, zero_comp], sub_zero]
  · rw [← F.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]

include hU in
/-- **`H ≅ i_* i^* H ⊞ j_* j^* H`** for a clopen `U` and its complement (stalkwise). -/
theorem isIso_clopenSplit (H : OSh X) : IsIso (clopenSplit U H) := by
  let i := zIncl (Bs := X) U
  let j := zIncl (Bs := X) Uᶜ
  have hi := isFiniteClosed_zIncl_clopen U hU
  have hj := isFiniteClosed_zIncl_clopen_compl U hU
  have h : ∀ y : X, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (clopenSplit U H).hom) := by
    intro y
    have : PreservesBinaryBiproducts (stalkG y) := preservesBinaryBiproducts_of_preservesBinaryProducts _
    have : (stalkG y).Additive := Functor.additive_of_preservesBinaryBiproducts _
    change IsIso ((stalkG y).map (clopenSplit U H))
    by_cases hy : y ∈ U
    · have : IsEmpty (Fib j y) := ⟨fun a => by
        have h1 : (a.1 : X) = y := a.2
        exact a.1.2 (by rw [h1]; exact hy)⟩
      have hB : IsZero ((stalkG y).obj ((oPush j).obj ((oPull j).obj H))) :=
        isZero_stalk_pushforward_of_isEmpty j hj ((oPull j).obj H) y
      have h1 := isIso_map_fst_of_isZero (stalkG y)
        (A := (oPush i).obj ((oPull i).obj H)) hB
      have h2 : IsIso ((stalkG y).map (cUnit i H)) := isIso_stalk_cUnit i hi Subtype.val_injective H ⟨y, hy⟩
      have he : (stalkG y).map (clopenSplit U H) ≫ (stalkG y).map biprod.fst = (stalkG y).map (cUnit i H) := by
        rw [← Functor.map_comp, clopenSplit, biprod.lift_fst]
      rw [← he] at h2
      exact IsIso.of_isIso_comp_right _ ((stalkG y).map biprod.fst)
    · have : IsEmpty (Fib i y) := ⟨fun a => by
        have h1 : (a.1 : X) = y := a.2
        exact hy (by rw [← h1]; exact a.1.2)⟩
      have hA : IsZero ((stalkG y).obj ((oPush i).obj ((oPull i).obj H))) :=
        isZero_stalk_pushforward_of_isEmpty i hi ((oPull i).obj H) y
      have h1 := isIso_map_snd_of_isZero (stalkG y)
        (B := (oPush j).obj ((oPull j).obj H)) hA
      have h2 : IsIso ((stalkG y).map (cUnit j H)) := isIso_stalk_cUnit j hj Subtype.val_injective H ⟨y, hy⟩
      have he : (stalkG y).map (clopenSplit U H) ≫ (stalkG y).map biprod.snd = (stalkG y).map (cUnit j H) := by
        rw [← Functor.map_comp, clopenSplit, biprod.lift_snd]
      rw [← he] at h2
      exact IsIso.of_isIso_comp_right _ ((stalkG y).map biprod.snd)
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso _ _ _ _ _ _ _ _ _ _ _ _
    (H : TopCat.Sheaf _ X) (_ : TopCat.Sheaf _ X) (clopenSplit U H) h

include hU in
/-- **Classes on a clopen subset are restrictions of global classes.** -/
theorem exists_ext_of_clopen (H : OSh X) {n : ℕ}
    (y : Ext.{0} (topFree (TopCat.of U)) ((oPull (zIncl (Bs := X) U)).obj H) n) :
    ∃ x : Ext.{0} (topFree X) H n, pullTop (zIncl (Bs := X) U) x = y := by
  have := isIso_clopenSplit U hU H
  have hi := isFiniteClosed_zIncl_clopen U hU
  let sec := biprod.inl ≫ inv (clopenSplit U H)
  have hs : sec ≫ cUnit (zIncl (Bs := X) U) H = 𝟙 _ := by
    have h1 : cUnit (zIncl (Bs := X) U) H = clopenSplit U H ≫ biprod.fst := (biprod.lift_fst _ _).symm
    rw [h1]
    change (biprod.inl ≫ inv (clopenSplit U H)) ≫ clopenSplit U H ≫ biprod.fst = _
    rw [Category.assoc, IsIso.inv_hom_id_assoc, biprod.inl_fst]
  let z := (anExtEquiv (zIncl (Bs := X) U) hi ((oPull (zIncl (Bs := X) U)).obj H) n).symm y
  refine ⟨z.comp (Ext.mk₀ sec) (add_zero n), ?_⟩
  have hu := anExtEquiv_unit (zIncl (Bs := X) U) hi H (z.comp (Ext.mk₀ sec) (add_zero n))
  change _ = (Ext.mk₀ (freePullIso _).inv).comp (Ext.mapExactFunctor (oPull _) _) (zero_add n) at hu
  rw [pullTop, ← hu]
  change anExtEquiv _ hi _ n ((z.comp (Ext.mk₀ sec) (add_zero n)).comp (Ext.mk₀ (cUnit _ H)) (add_zero n)) = y
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, hs, Ext.comp_mk₀_id, AddEquiv.apply_symm_apply]

end clopen

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
