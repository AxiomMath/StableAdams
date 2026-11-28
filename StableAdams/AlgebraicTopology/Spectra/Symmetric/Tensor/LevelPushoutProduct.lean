module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelFormulaNaturality
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.CategoryTheory.Monoidal.DayConvolution.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levels of the tensor pushout product

* `dayPtSmashIso_natural_left`: `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` is natural in `X`.
* `levIso n A K : (A ∧_𝕊 F_0 K)_n ≅ A_n ∧ K`, natural in `A` and `K` (`levIsoBi`).
* `level_pp_mono_weak`: for a level monomorphism `i` and a based `j` with mono underlying map, the
  tensor pushout product `i □ j` is a level monomorphism, and level weak if `i` is level weak or `j`
  is weak (the pushout-product clause of `symmetric-injective-level-model`).
-/

open CategoryTheory MonoidalCategory Limits Simplicial MorphismProperty Opposite
open scoped DayFunctor MonoidalCategory.ExternalProduct

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim SSet StableAdams.GammaSpaceHomotopyTheory ProjLevel

local notation "𝕊" => SymmetricSequence.sphere
local notation "𝔪" => FiniteBijection.mk

lemma assoc_whisker_aux_left {A A' B C C' K : PointedSSet.{0}} (g : A ⟶ A') (e : A ⊗ B ⟶ C)
    (e' : A' ⊗ B ⟶ C') (c : C ⟶ C') (h : g ▷ B ≫ e' = e ≫ c) :
    g ▷ (B ⊗ K) ≫ (α_ A' B K).inv ≫ e' ▷ K = ((α_ A B K).inv ≫ e ▷ K) ≫ c ▷ K := by
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, h, comp_whiskerRight,
    Category.assoc]

/-- **Naturality of `X ⊙ (Y ∧ K) ≅ (X ⊙ Y) ∧ K` in `X`.** -/
theorem dayPtSmashIso_natural_left (K : PointedSSet.{0}) {X X' : SymmetricSequence.{0}}
    (g : X ⟶ X') (Y : SymmetricSequence.{0}) :
    (g ▷ ptSmash K Y).natTrans ≫ (dayPtSmashIso K X' Y).hom =
      (dayPtSmashIso K X Y).hom ≫ Functor.whiskerRight (g ▷ Y).natTrans (tensorRight K) := by
  apply Functor.hom_ext_of_isLeftKanExtension (X ⊗ ptSmash K Y).functor
    (DayFunctor.η X (ptSmash K Y))
  refine NatTrans.ext (funext fun p => ?_)
  obtain ⟨x, y⟩ := p
  change (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (g ▷ ptSmash K Y).natTrans.app (x ⊗ y) ≫
      (dayPtSmashIso K X' Y).hom.app (x ⊗ y) =
    (DayFunctor.η X (ptSmash K Y)).app (x, y) ≫ (dayPtSmashIso K X Y).hom.app (x ⊗ y) ≫
      ((g ▷ Y).natTrans.app (x ⊗ y) ▷ K)
  rw [DayFunctor.η_app_comp_whiskerRight_natTrans_app_assoc, η_dayPtSmashIso_hom,
    η_dayPtSmashIso_hom_assoc]
  exact assoc_whisker_aux_left _ _ _ _
    (DayFunctor.η_app_comp_whiskerRight_natTrans_app g Y x y).symm

/-- `X ⊙ F_0^{seq} S⁰ ≅ X`. -/
noncomputable def unitR (X : SymmetricSequence.{0}) : X ⊗ Yk 0 ≅ X :=
  whiskerLeftIso X unitSeqIso ≪≫ ρ_ X

lemma unitR_natural {X X' : SymmetricSequence.{0}} (g : X ⟶ X') :
    g ▷ Yk 0 ≫ (unitR X').hom = (unitR X).hom ≫ g := by
  simp only [unitR, Iso.trans_hom, whiskerLeftIso_hom]
  rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

/-- **`(A ∧_𝕊 F_0 K)_n ≅ A_n ∧ K`.** -/
noncomputable def levIso (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSpectrum n).obj ((TK.obj A).obj K) ≅ (evSpectrum n).obj A ⊗ K :=
  (evSpectrum n).mapIso (relFreeIso 𝕊 A ((seqFree 0).obj K)) ≪≫
    (evSeq n).mapIso (whiskerLeftIso A.X (seqFreeSmashIso 0 K)) ≪≫
      (dayPtSmashIso K A.X (Yk 0)).app (𝔪 n) ≪≫
        (tensorRight K).mapIso ((evSeq n).mapIso (unitR A.X))

/-- The four pieces of `levIso`. -/
noncomputable abbrev rK (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSpectrum n).obj ((TK.obj A).obj K) ⟶ (evSeq n).obj (A.X ⊗ (seqFree 0).obj K) :=
  (evSpectrum n).map (relFreeHom 𝕊 A ((seqFree 0).obj K))

/-- The four pieces of `levIso`. -/
noncomputable abbrev wK (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSeq n).obj (A.X ⊗ (seqFree 0).obj K) ⟶ (evSeq n).obj (A.X ⊗ ptSmash K (Yk 0)) :=
  (evSeq n).map (A.X ◁ (seqFreeSmashIso 0 K).hom)

/-- The four pieces of `levIso`. -/
noncomputable abbrev dK (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSeq n).obj (A.X ⊗ ptSmash K (Yk 0)) ⟶ (evSeq n).obj (A.X ⊗ Yk 0) ⊗ K :=
  (dayPtSmashIso K A.X (Yk 0)).hom.app (𝔪 n)

/-- The four pieces of `levIso`. -/
noncomputable abbrev uK (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (evSeq n).obj (A.X ⊗ Yk 0) ⊗ K ⟶ (evSpectrum n).obj A ⊗ K :=
  (evSeq n).map (unitR A.X).hom ▷ K

lemma levIso_hom (n : ℕ) (A : SymmetricSpectrum) (K : PointedSSet.{0}) :
    (levIso n A K).hom = rK n A K ≫ wK n A K ≫ dK n A K ≫ uK n A K := rfl

lemma ev_rtModMap (n : ℕ) {A A' : SymmetricSpectrum} (f : A ⟶ A') {Y Y' : SymmetricSequence.{0}}
    (g : Y ⟶ Y') : (evSpectrum n).map (rtModMap 𝕊 f g) = (evSeq n).map (f.hom ⊗ₘ g) := by
  change (rtModMap 𝕊 f g).hom.natTrans.app _ = _
  rw [rtModMap_hom]
  rfl

lemma ladder4 {C : Type*} [Category C] {P₀ P₁ Q₀ Q₁ R₀ R₁ S₀ S₁ T₀ T₁ : C}
    {x : P₀ ⟶ P₁} {r : P₀ ⟶ Q₀} {r' : P₁ ⟶ Q₁} {a : Q₀ ⟶ Q₁} {w : Q₀ ⟶ R₀} {w' : Q₁ ⟶ R₁}
    {b : R₀ ⟶ R₁} {d : R₀ ⟶ S₀} {d' : R₁ ⟶ S₁} {c : S₀ ⟶ S₁} {u : S₀ ⟶ T₀} {u' : S₁ ⟶ T₁}
    {y : T₀ ⟶ T₁} (E1 : x ≫ r' = r ≫ a) (E2 : a ≫ w' = w ≫ b) (E3 : b ≫ d' = d ≫ c)
    (E4 : c ≫ u' = u ≫ y) : x ≫ r' ≫ w' ≫ d' ≫ u' = (r ≫ w ≫ d ≫ u) ≫ y := by
  rw [reassoc_of% E1, reassoc_of% E2, reassoc_of% E3, E4]
  simp only [Category.assoc]

lemma ev_rtModMap_id (n : ℕ) (A : SymmetricSpectrum) {Y Y' : SymmetricSequence.{0}} (g : Y ⟶ Y') :
    (evSpectrum n).map (rtModMap 𝕊 (𝟙 A) g) = (evSeq n).map (A.X ◁ g) := by
  rw [ev_rtModMap]
  exact congrArg (evSeq n).map (id_tensorHom A.X g)

lemma ev_rtModMap_id_right (n : ℕ) {A A' : SymmetricSpectrum} (f : A ⟶ A')
    (Y : SymmetricSequence.{0}) :
    (evSpectrum n).map (rtModMap 𝕊 f (𝟙 Y)) = (evSeq n).map (f.hom ▷ Y) := by
  rw [ev_rtModMap]
  exact congrArg (evSeq n).map (tensorHom_id f.hom Y)

lemma relFree_natK (A : SymmetricSpectrum) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (TK.obj A).map j ≫ relFreeHom 𝕊 A ((seqFree 0).obj L) =
      relFreeHom 𝕊 A ((seqFree 0).obj K) ≫ rtModMap 𝕊 (𝟙 A) ((seqFree 0).map j) :=
  (congrArg (· ≫ relFreeHom 𝕊 A ((seqFree 0).obj L))
    (id_tensorHom A ((freeSpectrum 0).map j)).symm).trans
    (relFreeHom_natural 𝕊 (𝟙 A) ((seqFree 0).map j))

lemma relFree_natA {A A' : SymmetricSpectrum} (f : A ⟶ A') (K : PointedSSet.{0}) :
    (TK.map f).app K ≫ relFreeHom 𝕊 A' ((seqFree 0).obj K) =
      relFreeHom 𝕊 A ((seqFree 0).obj K) ≫ rtModMap 𝕊 f (𝟙 ((seqFree 0).obj K)) :=
  (congrArg (· ≫ relFreeHom 𝕊 A' ((seqFree 0).obj K))
    ((congrArg (f ⊗ₘ ·) ((freeModuleFunctor 𝕊).map_id ((seqFree 0).obj K))).trans
      (tensorHom_id f ((freeSpectrum 0).obj K))).symm).trans
    (relFreeHom_natural 𝕊 f (𝟙 ((seqFree 0).obj K)))

private lemma heq_comp {C : Type*} [Category C] {N0 N1 N2 E0 E1 E2 : C}
    {f : N0 ⟶ N1} {g : N1 ⟶ N2} {f' : E0 ⟶ E1} {g' : E1 ⟶ E2}
    (e0 : N0 = E0) (e1 : N1 = E1) (e2 : N2 = E2)
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst e0 e1 e2
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private lemma eq_of_heq_sides {C : Type*} [Category C] {N0 N1 E0 E1 : C}
    {l r : N0 ⟶ N1} {l' r' : E0 ⟶ E1} (h : l = r) (e0 : N0 = E0) (e1 : N1 = E1)
    (hl : HEq l l') (hr : HEq r r') : l' = r' := by
  subst e0 e1
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hr
  exact h

/-- **Naturality of the level iso in `K`.** -/
theorem levIso_natK (n : ℕ) (A : SymmetricSpectrum) {K L : PointedSSet.{0}} (j : K ⟶ L) :
    (evSpectrum n).map ((TK.obj A).map j) ≫ (levIso n A L).hom =
      (levIso n A K).hom ≫ ((evSpectrum n).obj A ◁ j) := by
  have E1 : (evSpectrum n).map ((TK.obj A).map j) ≫ rK n A L =
      rK n A K ≫ (evSeq n).map (A.X ◁ (seqFree 0).map j) :=
    eq_of_heq_sides (((evSpectrum n).map_comp _ _).symm.trans
      ((congrArg (evSpectrum n).map (relFree_natK A j)).trans (((evSpectrum n).map_comp _ _).trans
        (congrArg (_ ≫ ·) (ev_rtModMap_id n A ((seqFree 0).map j)))))) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  have E2 : (evSeq n).map (A.X ◁ (seqFree 0).map j) ≫ wK n A L =
      wK n A K ≫ (evSeq n).map (A.X ◁ ptSmashMap j (Yk 0)) := by
    have hx : A.X ◁ (seqFree 0).map j ≫ A.X ◁ (seqFreeSmashIso 0 L).hom =
        A.X ◁ (seqFreeSmashIso 0 K).hom ≫ A.X ◁ ptSmashMap j (Yk 0) :=
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans ((congrArg (A.X ◁ ·)
        (seqFreeSmashIso_natural 0 j)).trans (MonoidalCategory.whiskerLeft_comp _ _ _))
    have hy := congrArg (evSeq n).map hx
    have hz : (evSeq n).map (A.X ◁ (seqFree 0).map j) ≫
          (evSeq n).map (A.X ◁ (seqFreeSmashIso 0 L).hom) =
        (evSeq n).map (A.X ◁ (seqFreeSmashIso 0 K).hom) ≫
          (evSeq n).map (A.X ◁ ptSmashMap j (Yk 0)) :=
      ((evSeq n).map_comp _ _).symm.trans (hy.trans ((evSeq n).map_comp _ _))
    exact eq_of_heq_sides hz rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  have E3 : (evSeq n).map (A.X ◁ ptSmashMap j (Yk 0)) ≫ dK n A L =
      dK n A K ≫ ((evSeq n).obj (A.X ⊗ Yk 0) ◁ j) :=
    NatTrans.congr_app (dayPtSmashIso_natural j A.X (Yk 0)) (𝔪 n)
  have E4 : ((evSeq n).obj (A.X ⊗ Yk 0) ◁ j) ≫ uK n A L = uK n A K ≫ ((evSpectrum n).obj A ◁ j) :=
    whisker_exchange ((evSeq n).map (unitR A.X).hom) j
  rw [levIso_hom, levIso_hom]
  exact ladder4 E1 E2 E3 E4

/-- **Naturality of the level iso in `A`.** -/
theorem levIso_natA (n : ℕ) {A A' : SymmetricSpectrum} (f : A ⟶ A') (K : PointedSSet.{0}) :
    (evSpectrum n).map ((TK.map f).app K) ≫ (levIso n A' K).hom =
      (levIso n A K).hom ≫ ((evSpectrum n).map f ▷ K) := by
  have E1 : (evSpectrum n).map ((TK.map f).app K) ≫ rK n A' K =
      rK n A K ≫ (evSeq n).map (f.hom ▷ (seqFree 0).obj K) :=
    eq_of_heq_sides (((evSpectrum n).map_comp _ _).symm.trans
      ((congrArg (evSpectrum n).map (relFree_natA f K)).trans (((evSpectrum n).map_comp _ _).trans
        (congrArg (_ ≫ ·) (ev_rtModMap_id_right n f ((seqFree 0).obj K)))))) rfl rfl
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl) (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  have E2 : (evSeq n).map (f.hom ▷ (seqFree 0).obj K) ≫ wK n A' K =
      wK n A K ≫ (evSeq n).map (f.hom ▷ ptSmash K (Yk 0)) := by
    have hx : f.hom ▷ (seqFree 0).obj K ≫ A'.X ◁ (seqFreeSmashIso 0 K).hom =
        A.X ◁ (seqFreeSmashIso 0 K).hom ≫ f.hom ▷ ptSmash K (Yk 0) :=
      (whisker_exchange f.hom (seqFreeSmashIso 0 K).hom).symm
    have hy := congrArg (evSeq n).map hx
    have hz : (evSeq n).map (f.hom ▷ (seqFree 0).obj K) ≫
          (evSeq n).map (A'.X ◁ (seqFreeSmashIso 0 K).hom) =
        (evSeq n).map (A.X ◁ (seqFreeSmashIso 0 K).hom) ≫
          (evSeq n).map (f.hom ▷ ptSmash K (Yk 0)) :=
      ((evSeq n).map_comp _ _).symm.trans (hy.trans ((evSeq n).map_comp _ _))
    exact eq_of_heq_sides hz rfl rfl (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
      (heq_comp rfl rfl rfl HEq.rfl HEq.rfl)
  have E3 : (evSeq n).map (f.hom ▷ ptSmash K (Yk 0)) ≫ dK n A' K =
      dK n A K ≫ ((evSeq n).map (f.hom ▷ Yk 0) ▷ K) :=
    NatTrans.congr_app (dayPtSmashIso_natural_left K f.hom (Yk 0)) (𝔪 n)
  have E4 : ((evSeq n).map (f.hom ▷ Yk 0) ▷ K) ≫ uK n A' K =
      uK n A K ≫ ((evSpectrum n).map f ▷ K) :=
    (comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ K) (((evSeq n).map_comp _ _).symm.trans
      ((congrArg (evSeq n).map (unitR_natural f.hom)).trans ((evSeq n).map_comp _ _)))).trans
        (comp_whiskerRight _ _ _))
  rw [levIso_hom, levIso_hom]
  exact ladder4 E1 E2 E3 E4

/-- **The level iso as an isomorphism of bifunctors.** -/
noncomputable def levIsoBi (n : ℕ) :
    TK ⋙ (Functor.whiskeringRight PointedSSet.{0} SymmetricSpectrum PointedSSet.{0}).obj
      (evSpectrum n) ≅ evSpectrum n ⋙ curriedTensor PointedSSet.{0} :=
  NatIso.ofComponents (fun A => NatIso.ofComponents (fun K => levIso n A K)
    (fun j => levIso_natK n A j)) (fun f => by
      ext K : 2
      exact levIso_natA n f K)

/-- **Levels of the tensor pushout product** (pushout-product clause of
`symmetric-injective-level-model`): for a level monomorphism `i` and a based `j` with monomorphic
underlying map, `i □ j` is a level monomorphism, level weak if `i` is level weak or `j` is weak. -/
theorem level_pp_mono_weak {A A' : SymmetricSpectrum} (i : A ⟶ A') (hi : levelMono i)
    {K L : PointedSSet.{0}} (j : K ⟶ L) (hj : Mono j.right) (n : ℕ) :
    Mono (lev n (ppSq i j).ι) ∧ (SSetW.IsWeakEquivalence (lev n i) ∨
      SSetW.IsWeakEquivalence j.right → SSetW.IsWeakEquivalence (lev n (ppSq i j).ι)) := by
  let sq1 := ptoMap (ppSq i j) (evSpectrum n)
  let sq2 := sq1.ofNatIso (levIsoBi n)
  let sq3 := Functor.PushoutObjObj.ofHasPushout (evSpectrum n ⋙ curriedTensor PointedSSet.{0}) i j
  have e := (CategoryTheory.Under.forget _).mapArrow.mapIso (ptoArrowIso sq2 sq3)
  have H := ptPP_mono_weak ((evSpectrum n).map i) j (hi n) hj
  have M := mono_weak_of_arrowIso' (f := sq2.ι.right) (g := sq3.ι.right) e
  have h3 : sq3.ι = ptPP ((evSpectrum n).map i) j := rfl
  have h2 : sq2.ι.right = lev n (ppSq i j).ι ≫ (levIso n A' L).hom.right := rfl
  have iso1 : IsIso (levIso n A' L).hom.right :=
    inferInstanceAs (IsIso ((CategoryTheory.Under.forget _).map (levIso n A' L).hom))
  rw [h3] at M
  refine ⟨?_, fun hw => ?_⟩
  · have := M.1 H.1
    rw [h2] at this
    exact @mono_of_mono _ _ _ _ _ _ _ this
  · have := M.2 (H.2 hw)
    rw [h2] at this
    exact SSetW.IsWeakEquivalence.of_comp_left (@SSetW.isWeakEquivalence_of_isIso _ _ _ iso1) this

end StableAdams.SectionedFibrationClassification.SymSp
