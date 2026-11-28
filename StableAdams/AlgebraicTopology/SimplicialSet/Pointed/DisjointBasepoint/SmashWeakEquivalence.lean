module

import all TauCeti.Topology.PathSpace.Moore
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FinitelyPresentable
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct

@[expose] public section

/-!
# Smashing a pointed simplicial set with `K₊ → L₊`

For a based simplicial set `X` (Tau Ceti model, `Under Δ[0]`) and a monomorphism `h : K ⟶ L` of
simplicial sets, the underlying map of `X ◁ h₊ : X ∧ K₊ ⟶ X ∧ L₊` is a monomorphism, and a
Kan–Quillen weak equivalence if `h` is (`smash_plus_mono_weak`).  Proof: transport along the
explicit comparison `PtSSet.smash (toSP X) (toSP Y) ≅ toSP (X ∧ Y)` (`smashCmpIso`, natural by
`smashCmp_natural`) to the pointed pushout-product theorem
`StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.smashPP_cofibration` applied to the basepoint inclusion `∗ ⟶ toSP X`;
its pushout corner is an isomorphism because `∗ ∧ Z` is the point.
-/

open CategoryTheory MonoidalCategory Limits Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

/-- Lifting against `Z ⨿ h` reduces to lifting against `h`. -/
theorem hasLiftingProperty_coprod_map {C : Type*} [Category C] [HasBinaryCoproducts C]
    (Z : C) {A B : C} (h : A ⟶ B) {X Y : C} (p : X ⟶ Y) [HasLiftingProperty h p] :
    HasLiftingProperty (coprod.map (𝟙 Z) h) p := by
  refine ⟨fun {u v} sq => ?_⟩
  have sq0 : CommSq (coprod.inr ≫ u) h p (coprod.inr ≫ v) := ⟨by
    rw [Category.assoc, sq.w, coprod.inr_map_assoc]⟩
  exact ⟨⟨{ l := coprod.desc (coprod.inl ≫ u) sq0.lift
            fac_left := by
              apply coprod.hom_ext
              · rw [coprod.inl_map_assoc, Category.id_comp, coprod.inl_desc]
              · rw [coprod.inr_map_assoc, coprod.inr_desc, sq0.fac_left]
            fac_right := by
              apply coprod.hom_ext
              · rw [coprod.inl_desc_assoc, Category.assoc, sq.w, coprod.inl_map_assoc,
                  Category.id_comp]
              · rw [coprod.inr_desc_assoc, sq0.fac_right] }⟩⟩

lemma llp_coprod_map {C : Type*} [Category C] [HasBinaryCoproducts C] (T : MorphismProperty C)
    (Z : C) {A B : C} (h : A ⟶ B) (hh : T.llp h) : T.llp (coprod.map (𝟙 Z) h) :=
  fun _ _ p hp => by
    have := hh _ hp
    exact hasLiftingProperty_coprod_map Z h p

lemma toSSet_toSP_map {X Y : PointedSSet.{0}} (g : X ⟶ Y) :
    PtSSet.toSSet.map (PointedSSet.toSimplicialPointed.map g) = g.right := rfl

/-- `∗ ∧ Z` is initial (it is the point). -/
noncomputable def isInitialSmashPt (Z : PtSSet.{0}) : IsInitial (PtSSet.smash ptPt Z) := by
  refine IsInitial.ofUniqueHom (fun W => ?_) (fun W f => ?_)
  · exact
      { app := fun n => ⟨fun _ => (W.obj n).point, rfl⟩
        naturality := fun _ _ θ => Pointed.Hom.ext (funext fun _ => ((W.map θ).map_point).symm) }
  · refine NatTrans.ext (funext fun n => PointedSmash.hom_ext fun x y => ?_)
    have hx : x = (ptPt.{0}.obj n).point := Subsingleton.elim (α := PUnit) _ _
    subst hx
    rw [PointedSmash.mk_point_left]
    exact (f.app n).map_point

instance isIso_smashMap_ptPt {K L : PtSSet.{0}} (j : K ⟶ L) :
    IsIso (PtSSet.smashMap (𝟙 ptPt) j) :=
  ⟨⟨(isInitialSmashPt L).to _, (isInitialSmashPt K).hom_ext _ _,
    (isInitialSmashPt L).hom_ext _ _⟩⟩

lemma mono_toSSet_fromPtPt (X : PtSSet.{0}) : Mono (PtSSet.toSSet.map (fromPtPt X)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  exact Subsingleton.elim (α := PUnit) a b

lemma mono_iso_comp {A B C D E : SSet.{0}} (e1 : A ≅ B) (f : B ⟶ C) (g : C ⟶ D) (e2 : D ≅ E)
    (hf : IsIso f) (hg : Mono g) : Mono (e1.hom ≫ f ≫ g ≫ e2.hom) := by
  infer_instance

lemma weak_iso_comp {A B C D E : SSet.{0}} (e1 : A ≅ B) (f : B ⟶ C) (g : C ⟶ D) (e2 : D ≅ E)
    (hf : IsIso f) (hg : SSetW.IsWeakEquivalence g) :
    SSetW.IsWeakEquivalence (e1.hom ≫ f ≫ g ≫ e2.hom) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp ((SSetW.isWeakEquivalence_of_isIso _).comp
    (hg.comp (SSetW.isWeakEquivalence_of_isIso _)))

/-- **`X ∧ h₊` is a monomorphism, weak if `h` is.** -/
theorem smash_plus_mono_weak (X : PointedSSet.{0}) {K L : SSet.{0}} (h : K ⟶ L) [Mono h] :
    Mono (X ◁ plus.map h).right ∧
      (SSetW.IsWeakEquivalence h → SSetW.IsWeakEquivalence (X ◁ plus.map h).right) := by
  let j := plus.map h
  have hjm : Mono j.right := by
    have : I.rlp.llp h := by rw [KanQuillen.llp_rlp_I]; exact monomorphisms.infer_property h
    have h2 := llp_coprod_map I.rlp Δ[0] h this
    rw [KanQuillen.llp_rlp_I] at h2
    exact h2
  have hjw : SSetW.IsWeakEquivalence h → SSetW.IsWeakEquivalence j.right := by
    intro hw
    have ha : anodyneExtensions h :=
      KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _
        ⟨monomorphisms.infer_property h, hw⟩
    exact KanQuillen.anodyneExtensions_le_weakEquivalences _
      (llp_coprod_map (fibrations SSet.{0}) Δ[0] h ha)
  let X' := PointedSSet.toSimplicialPointed.obj X
  let j' := PointedSSet.toSimplicialPointed.map j
  have H := smashPP_cofibration (fromPtPt X') j' (mono_toSSet_fromPtPt X') hjm
  have hinl : PtSSet.smashMap (𝟙 X') j' = pushout.inl _ _ ≫ smashPP (fromPtPt X') j' :=
    (inl_smashPP _ _).symm
  have hcmp : PointedSSet.toSimplicialPointed.map (X ◁ j) =
      (smashCmpIso X (plus.obj K)).inv ≫ PtSSet.smashMap (𝟙 X') j' ≫ (smashCmpIso X (plus.obj L)).hom := by
    have := smashCmp_natural (𝟙 X) j
    rw [CategoryTheory.Functor.map_id, id_tensorHom] at this
    change PtSSet.smashMap (𝟙 X') j' ≫ (smashCmpIso X (plus.obj L)).hom = (smashCmpIso X (plus.obj K)).hom ≫ _ at this
    rw [this, Iso.inv_hom_id_assoc]
  have e : (X ◁ j).right = (PtSSet.toSSet.mapIso (smashCmpIso X (plus.obj K))).symm.hom ≫
      PtSSet.toSSet.map (pushout.inl _ _) ≫ PtSSet.toSSet.map (smashPP (fromPtPt X') j') ≫
        (PtSSet.toSSet.mapIso (smashCmpIso X (plus.obj L))).hom := by
    rw [← toSSet_toSP_map, hcmp, hinl]
    simp only [Functor.map_comp, Category.assoc, Functor.mapIso_inv, Functor.mapIso_hom]
    rfl
  have hpo : IsIso (PtSSet.toSSet.map (pushout.inl (PtSSet.smashMap (fromPtPt X')
      (𝟙 (PointedSSet.toSimplicialPointed.obj (plus.obj K)))) (PtSSet.smashMap (𝟙 ptPt) j'))) :=
    inferInstance
  constructor
  · rw [e]
    exact mono_iso_comp _ _ _ _ hpo H.1
  · intro hw
    rw [e]
    exact weak_iso_comp _ _ _ _ hpo (H.2 (Or.inr (hjw hw)))

end StableAdams.SectionedFibrationClassification.SymSp
