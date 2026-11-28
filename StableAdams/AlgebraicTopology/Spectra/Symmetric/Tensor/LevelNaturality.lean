module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Subspectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality and equivariance of the levels of the tensor `E ∧_𝕊 F₀K`

* `ptSmashHom`: functoriality of the levelwise smash `Y ↦ Y ∧ K` in `Y`;
  `dayPtSmashIso_natural_right`: `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` is natural in `Y`.
* `seqFreeUnitSmashIso_eq`: the two identifications `F₀^{seq}K ≅ 𝟙 ∧ K` agree.
* `spTensorKLevelIso_eq_levIso`: the level isomorphism `spTensorKLevelIso` is
  `levIso` (natural in `E` and `K`).
* `levFunIso A K : (A ∧_𝕊 F₀K).functor ≅ A.functor ⋙ (- ∧ K)`, an isomorphism of functors on
  `FiniteBijection` whose components are `levIso`; hence `Σ_n`-equivariance.
-/

open CategoryTheory MonoidalCategory Limits Opposite
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace StableAdams.SectionedFibrationClassification.SymSp

universe u v

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim ProjLevel

local notation "𝔽" => FiniteBijection
local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

/-- The levelwise smash is functorial in the symmetric sequence. -/
noncomputable def ptSmashHom (K : PointedSSet.{0}) {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') :
    ptSmash K Y ⟶ ptSmash K Y' :=
  ⟨Functor.whiskerRight g.natTrans (tensorRight K)⟩

lemma ptSmashHom_app (K : PointedSSet.{0}) {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') (b : 𝔽) :
    (ptSmashHom K g).natTrans.app b = g.natTrans.app b ▷ K := rfl

lemma ptSmashHom_comp (K : PointedSSet.{0}) {Y Y' Y'' : SymmetricSequence.{0}} (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : ptSmashHom K (g ≫ g') = ptSmashHom K g ≫ ptSmashHom K g' :=
  DayFunctor.hom_ext (NatTrans.ext (funext fun _ => comp_whiskerRight _ _ _))

lemma assoc_whisker_aux_right {A B B' C C' K : PointedSSet.{0}} (g : B ⟶ B') (e : A ⊗ B ⟶ C)
    (e' : A ⊗ B' ⟶ C') (c : C ⟶ C') (h : A ◁ g ≫ e' = e ≫ c) :
    A ◁ (g ▷ K) ≫ (α_ A B' K).inv ≫ e' ▷ K = ((α_ A B K).inv ≫ e ▷ K) ≫ c ▷ K := by
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight, h, comp_whiskerRight,
    Category.assoc]

/-- **Naturality of `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` in `Y`.** -/
theorem dayPtSmashIso_natural_right (K : PointedSSet.{0}) (X : SymmetricSequence.{0})
    {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') :
    (X ◁ ptSmashHom K g).natTrans ≫ (dayPtSmashIso K X Y').hom =
      (dayPtSmashIso K X Y).hom ≫ Functor.whiskerRight (X ◁ g).natTrans (tensorRight K) := by
  apply Functor.hom_ext_of_isLeftKanExtension (X ⊗ ptSmash K Y).functor
    (DayFunctor.η X (ptSmash K Y))
  refine NatTrans.ext (funext fun p => ?_)
  obtain ⟨x, y⟩ := p
  change (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (X ◁ ptSmashHom K g).natTrans.app (x ⊗ y) ≫
      (dayPtSmashIso K X Y').hom.app (x ⊗ y) =
    (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (dayPtSmashIso K X Y).hom.app (x ⊗ y) ≫
      ((X ◁ g).natTrans.app (x ⊗ y) ▷ K)
  rw [DayFunctor.η_app_comp_whiskerLeft_natTrans_app_assoc, η_dayPtSmashIso_hom,
    η_dayPtSmashIso_hom_assoc]
  exact assoc_whisker_aux_right _ _ _ _
    (DayFunctor.η_app_comp_whiskerLeft_natTrans_app X g x y).symm

/-- The degree-zero generator of `F₀^{seq}K`. -/
noncomputable abbrev ιz (K : PointedSSet.{0}) : K ⟶ ((seqFree 0).obj K).functor.obj (𝔪 0) :=
  Sigma.ι (fun _ : 𝔪 0 ⟶ 𝔪 0 => K) (𝟙 _)

lemma corep_unique_hom {C : Type u} [Category.{v} C] {F : C ⥤ Type v} {X X' : C}
    (e : F.CorepresentableBy X) (e' : F.CorepresentableBy X') :
    e.homEquiv (e.uniqueUpToIso e').hom = e'.homEquiv (𝟙 X') := by
  change e.homEquiv (e.homEquiv.symm (e'.homEquiv (𝟙 X'))) = _
  exact Equiv.apply_symm_apply _ _

lemma seqFreeCorep_homEquiv (K : PointedSSet.{0}) {H : SymmetricSequence.{0}}
    (f : (seqFree 0).obj K ⟶ H) :
    (seqFreeCorep 0 K).homEquiv f = ιz K ≫ f.natTrans.app (𝔪 0) := by
  change (seqFreeAdj 0).homEquiv _ _ f = _
  rw [Adjunction.homEquiv_unit, seqFreeAdj_unit_app]
  rfl

lemma seqFree_hom_ext0 {K : PointedSSet.{0}} {H : SymmetricSequence.{0}}
    {f g : (seqFree 0).obj K ⟶ H}
    (h : ιz K ≫ f.natTrans.app (𝔪 0) = ιz K ≫ g.natTrans.app (𝔪 0)) : f = g := by
  apply (seqFreeCorep 0 K).homEquiv.injective
  rw [seqFreeCorep_homEquiv, seqFreeCorep_homEquiv]
  exact h

lemma ιz_unitSeqIso : ιz (𝟙_ PointedSSet.{0}) ≫ unitSeqIso.hom.natTrans.app (𝔪 0) =
    DayFunctor.ν FiniteBijection PointedSSet.{0} := by
  rw [← seqFreeCorep_homEquiv]
  refine (corep_unique_hom (seqFreeCorep 0 _) unitCorep).trans ?_
  exact Category.comp_id (DayFunctor.ν FiniteBijection PointedSSet.{0})

lemma ιz_seqFreeUnitSmashIso (K : PointedSSet.{0}) :
    ιz K ≫ (seqFreeUnitSmashIso K).hom.natTrans.app (𝔪 0) =
      (λ_ K).inv ≫ DayFunctor.ν FiniteBijection PointedSSet.{0} ▷ K := by
  rw [← seqFreeCorep_homEquiv]
  refine (corep_unique_hom (seqFreeCorep 0 K) (unitSmashCorep K)).trans ?_
  change unitSmashHomEquiv K _ (𝟙 _) = _
  rw [unitSmashHomEquiv_apply]
  exact congrArg ((λ_ K).inv ≫ ·) (Category.comp_id (DayFunctor.ν FiniteBijection PointedSSet.{0} ▷ K))

/-- The two identifications `F₀^{seq}K ≅ 𝟙 ∧ K` agree. -/
lemma seqFreeUnitSmashIso_eq (K : PointedSSet.{0}) :
    (seqFreeUnitSmashIso K).hom = (seqFreeSmashIso 0 K).hom ≫ ptSmashHom K unitSeqIso.hom := by
  apply seqFree_hom_ext0
  rw [ιz_seqFreeUnitSmashIso]
  refine Eq.trans ?_ (ι_psiApp_assoc 0 K (𝔪 0) (𝟙 _) _).symm
  have e := congrArg (fun t => (λ_ K).inv ≫ t ▷ K) ιz_unitSeqIso
  simp only [comp_whiskerRight] at e
  exact e.symm

lemma dK_unit (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSeq n).map (A.X ◁ ptSmashHom K unitSeqIso.hom) ≫
        (dayPtSmashIso K A.X (𝟙_ SymmetricSequence.{0})).hom.app (𝔪 n) ≫
          ((evSeq n).map (ρ_ A.X).hom ▷ K) =
      dK n A K ≫ uK n A K := by
  have h := NatTrans.congr_app (dayPtSmashIso_natural_right K A.X unitSeqIso.hom) (𝔪 n)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at h
  change (A.X ◁ ptSmashHom K unitSeqIso.hom).natTrans.app (𝔪 n) ≫
      (dayPtSmashIso K A.X (𝟙_ SymmetricSequence.{0})).hom.app (𝔪 n) ≫
        ((ρ_ A.X).hom.natTrans.app (𝔪 n) ▷ K) =
    (dayPtSmashIso K A.X (Yk 0)).hom.app (𝔪 n) ≫ ((unitR A.X).hom.natTrans.app (𝔪 n) ▷ K)
  rw [reassoc_of% h]
  refine congrArg ((dayPtSmashIso K A.X (Yk 0)).hom.app (𝔪 n) ≫ ·) ?_
  exact (comp_whiskerRight _ _ K).symm

/-- **The level isomorphism `spTensorKLevelIso` is `levIso`**, hence natural in `E` and `K`. -/
theorem spTensorKLevelIso_eq_levIso (K : PointedSSet.{0}) (E : SymmetricSpectrum) (n : ℕ) :
    spTensorKLevelIso K E n = levIso n E K := by
  apply Iso.ext
  change rK n E K ≫ ((evSeq n).map (E.X ◁ (seqFreeUnitSmashIso K).hom) ≫
      (dayPtSmashIso K E.X (𝟙_ _)).hom.app (𝔪 n) ≫ ((evSeq n).map (ρ_ E.X).hom ▷ K)) =
    rK n E K ≫ wK n E K ≫ dK n E K ≫ uK n E K
  refine congrArg (rK n E K ≫ ·) ?_
  rw [seqFreeUnitSmashIso_eq, MonoidalCategory.whiskerLeft_comp, Functor.map_comp, Category.assoc]
  exact congrArg (wK n E K ≫ ·) (dK_unit n E K)

/-! ### The level isomorphism as an isomorphism of functors on `FiniteBijection` -/

/-- `- ∧ K` applied to an isomorphism of symmetric sequences. -/
noncomputable def ptSmashIso (K : PointedSSet.{0}) {Y Y' : SymmetricSequence.{0}} (e : Y ≅ Y') :
    ptSmash K Y ≅ ptSmash K Y' where
  hom := ptSmashHom K e.hom
  inv := ptSmashHom K e.inv
  hom_inv_id := DayFunctor.hom_ext (NatTrans.ext (funext fun b => by
    change e.hom.natTrans.app b ▷ K ≫ e.inv.natTrans.app b ▷ K = 𝟙 _
    rw [← comp_whiskerRight, ← NatTrans.comp_app, ← DayFunctor.comp_natTrans, e.hom_inv_id]
    exact MonoidalCategory.id_whiskerRight _ _))
  inv_hom_id := DayFunctor.hom_ext (NatTrans.ext (funext fun b => by
    change e.inv.natTrans.app b ▷ K ≫ e.hom.natTrans.app b ▷ K = 𝟙 _
    rw [← comp_whiskerRight, ← NatTrans.comp_app, ← DayFunctor.comp_natTrans, e.inv_hom_id]
    exact MonoidalCategory.id_whiskerRight _ _))

/-- `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` as an isomorphism of symmetric sequences. -/
noncomputable def dayPtSmashSeqIso (K : PointedSSet.{0}) (X Y : SymmetricSequence.{0}) :
    X ⊗ ptSmash K Y ≅ ptSmash K (X ⊗ Y) where
  hom := ⟨(dayPtSmashIso K X Y).hom⟩
  inv := ⟨(dayPtSmashIso K X Y).inv⟩
  hom_inv_id := DayFunctor.hom_ext (dayPtSmashIso K X Y).hom_inv_id
  inv_hom_id := DayFunctor.hom_ext (dayPtSmashIso K X Y).inv_hom_id

/-- `Θ_X : X ⊙ F₀^{seq}K ≅ X ∧ K` (levelwise smash) as an isomorphism of symmetric sequences. -/
noncomputable def thetaIso (K : PointedSSet.{0}) (X : SymmetricSequence.{0}) :
    X ⊗ (seqFree 0).obj K ≅ ptSmash K X :=
  whiskerLeftIso X (seqFreeSmashIso 0 K) ≪≫ dayPtSmashSeqIso K X (Yk 0) ≪≫ ptSmashIso K (unitR X)

/-- The level isomorphism as an isomorphism of symmetric sequences
`(A ∧_𝕊 F₀K) ≅ A ∧ K`. -/
noncomputable def levSeqIso (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    ((TK.obj A).obj K).X ≅ ptSmash K A.X :=
  (Mod.forget 𝕊).mapIso (relFreeIso 𝕊 A ((seqFree 0).obj K)) ≪≫ thetaIso K A.X

/-- Naturality of `spTensorKLevelIso` in `K`. -/
theorem spTensorKLevelIso_natK (n : ℕ) (E : SymmetricSpectrum) {K L : PointedSSet.{0}}
    (j : K ⟶ L) :
    (evSpectrum n).map ((TK.obj E).map j) ≫ (spTensorKLevelIso L E n).hom =
      (spTensorKLevelIso K E n).hom ≫ ((evSpectrum n).obj E ◁ j) := by
  rw [spTensorKLevelIso_eq_levIso, spTensorKLevelIso_eq_levIso]
  exact levIso_natK n E j

end StableAdams.SectionedFibrationClassification.SymSp
