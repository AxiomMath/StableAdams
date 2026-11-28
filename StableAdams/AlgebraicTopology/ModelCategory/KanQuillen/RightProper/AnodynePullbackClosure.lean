module

public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.AnodynePullback
public import Mathlib.CategoryTheory.Adhesive.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.PullbackColimit
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FillingFunctor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closure properties of `PBA`

`PBA` (maps whose pullbacks along Kan fibrations are anodyne) is stable under arrow isomorphisms, cobase change
along monomorphisms (van Kampen pushouts in the adhesive category `SSet`), coproducts and `ℕ`-indexed
transfinite compositions (pullback along a Kan fibration preserves colimits, `PBColim.PC_isColimit`).

Support for `simplicial-right-properness` (gamma-spaces section; provenance: topology-classification).
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RightProper

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen PBColim

/-- To check `PBA j`, it suffices to exhibit, for each Kan fibration, one pullback square with anodyne top. -/
lemma PBA_of_exists {X Y : SSet.{u}} {j : X ⟶ Y}
    (H : ∀ ⦃E : SSet.{u}⦄ (p : E ⟶ Y) [Fibration p], ∃ (P : SSet.{u}) (fst : P ⟶ E) (snd : P ⟶ X),
      IsPullback fst snd p j ∧ anodyneExtensions fst) : PBA j := by
  intro E P p _ fst snd h
  obtain ⟨P', fst', snd', h', ha⟩ := H p
  have e : fst = (h.isoIsPullback _ _ h').hom ≫ fst' := (h.isoIsPullback_hom_fst _ _ h').symm
  rw [e]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) ha

/-- `PBA` respects isomorphisms of arrows. -/
lemma PBA_of_arrowIso {X Y X' Y' : SSet.{u}} {j : X ⟶ Y} {j' : X' ⟶ Y'} (e : CategoryTheory.Arrow.mk j ≅ CategoryTheory.Arrow.mk j')
    (hj' : PBA j') : PBA j :=
  PBA_of_retract (Retract.ofIso e) hj'

lemma PBA_iso_comp {X X' Y : SSet.{u}} (e : X' ≅ X) {j : X ⟶ Y} (hj : PBA j) : PBA (e.hom ≫ j) :=
  PBA_of_arrowIso (CategoryTheory.Arrow.isoMk' (e.hom ≫ j) j e (Iso.refl _) (by simp)) hj

/-! ### Cobase change along monomorphisms -/

instance : Adhesive SSet.{u} := inferInstanceAs (Adhesive (SimplexCategoryᵒᵖ ⥤ Type u))

/-- **`PBA` is stable under cobase change along monomorphisms.** -/
lemma PBA_of_isPushout {A X B Y : SSet.{u}} {f : A ⟶ X} {j : A ⟶ B} {q : X ⟶ Y} {g : B ⟶ Y}
    (sq : IsPushout f j q g) [Mono j] (hj : PBA j) : PBA q := by
  refine PBA_of_exists (fun E π _ => ⟨_, pullback.fst π q, pullback.snd π q, IsPullback.of_hasPullback π q, ?_⟩)
  let αX := pullback.snd π q
  let f' := pullback.fst αX f
  let αW := pullback.snd αX f
  have hf : IsPullback f' αW αX f := IsPullback.of_hasPullback αX f
  have hq : IsPullback (pullback.fst π q) αX π q := IsPullback.of_hasPullback π q
  have hgg : IsPullback (pullback.fst π g) (pullback.snd π g) π g := IsPullback.of_hasPullback π g
  let g' : pullback αX f ⟶ pullback π g := pullback.lift (f' ≫ pullback.fst π q) (αW ≫ j) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hf.w, Category.assoc, Category.assoc, sq.w])
  have hg'1 : g' ≫ pullback.fst π g = f' ≫ pullback.fst π q := pullback.lift_fst _ _ _
  have hg'2 : g' ≫ pullback.snd π g = αW ≫ j := pullback.lift_snd _ _ _
  have outer : IsPullback (g' ≫ pullback.fst π g) αW π (j ≫ g) := by
    rw [hg'1, ← sq.w]
    exact hf.paste_horiz hq
  have hg : IsPullback g' αW (pullback.snd π g) j := IsPullback.of_right outer hg'2 hgg
  have hvk := Adhesive.van_kampen' sq
  have hpo : IsPushout f' g' (pullback.fst π q) (pullback.fst π g) :=
    (hvk f' g' (pullback.fst π q) (pullback.fst π g) αW αX (pullback.snd π g) π hf hg hq.toCommSq
      hgg.toCommSq ⟨hg'1.symm⟩).2 ⟨hq, hgg⟩
  have ha : anodyneExtensions g' := hj (pullback.snd π g) g' αW hg
  exact anodyneExtensions.of_isPushout hpo ha
/-! ### Colimits of pulled-back diagrams -/

lemma isPullback_canonical_of_eq {S E X : SSet.{u}} (π : E ⟶ S) {g g' : X ⟶ S} (e : g' = g) :
    IsPullback (pullback.fst π g') (pullback.snd π g') π g := by
  subst e
  exact IsPullback.of_hasPullback π g'

section Colim

variable {K : Type*} [Category K] [HasColimitsOfShape K (Type u)]

/-- The transition maps of the pulled-back diagram are pullbacks of the original ones. -/
lemma isPullback_PF_map {S E : SSet.{u}} (π : E ⟶ S) {F : K ⥤ SSet.{u}} (c : Cocone F) (g : c.pt ⟶ S)
    {k k' : K} (φ : k ⟶ k') :
    IsPullback ((PF π c g).map φ) (pullback.snd π (c.ι.app k ≫ g)) (pullback.snd π (c.ι.app k' ≫ g))
      (F.map φ) := by
  have outer : IsPullback ((PF π c g).map φ ≫ pullback.fst π (c.ι.app k' ≫ g)) (pullback.snd π (c.ι.app k ≫ g))
      π (F.map φ ≫ c.ι.app k' ≫ g) := by
    rw [PF_map_fst, ← Category.assoc, c.w]
    exact IsPullback.of_hasPullback _ _
  exact IsPullback.of_right outer (PF_map_snd π c g φ) (IsPullback.of_hasPullback _ _)

/-- The map of pullbacks induced by a map over the base. -/
noncomputable def mapPB {S E A B : SSet.{u}} (π : E ⟶ S) {a : A ⟶ S} {b : B ⟶ S} (v : A ⟶ B) (e : a = v ≫ b) :
    pullback π a ⟶ pullback π b :=
  pullback.lift (pullback.fst π a) (pullback.snd π a ≫ v) (by rw [pullback.condition, e, Category.assoc])

@[reassoc (attr := simp)]
lemma mapPB_fst {S E A B : SSet.{u}} (π : E ⟶ S) {a : A ⟶ S} {b : B ⟶ S} (v : A ⟶ B) (e : a = v ≫ b) :
    mapPB π v e ≫ pullback.fst π b = pullback.fst π a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma mapPB_snd {S E A B : SSet.{u}} (π : E ⟶ S) {a : A ⟶ S} {b : B ⟶ S} (v : A ⟶ B) (e : a = v ≫ b) :
    mapPB π v e ≫ pullback.snd π b = pullback.snd π a ≫ v := pullback.lift_snd _ _ _

lemma isPullback_mapPB {S E A B : SSet.{u}} (π : E ⟶ S) {a : A ⟶ S} {b : B ⟶ S} (v : A ⟶ B) (e : a = v ≫ b) :
    IsPullback (mapPB π v e) (pullback.snd π a) (pullback.snd π b) v := by
  have outer : IsPullback (mapPB π v e ≫ pullback.fst π b) (pullback.snd π a) π (v ≫ b) := by
    rw [mapPB_fst]
    exact isPullback_canonical_of_eq π e
  exact IsPullback.of_right outer (mapPB_snd π v e) (IsPullback.of_hasPullback _ _)

/-- **`PBA` is stable under colimits of shape `K`**, whenever anodyne extensions are. -/
lemma PBA_colimitsOfShape [anodyneExtensions.{u}.IsStableUnderColimitsOfShape K] {W : MorphismProperty SSet.{u}}
    (hW : W ≤ PBA) {X Y : SSet.{u}} {φ : X ⟶ Y} (hφ : W.colimitsOfShape K φ) : PBA φ := by
  obtain ⟨X₁, X₂, c₁, c₂, h₁, h₂, α, hα⟩ := hφ
  let φ0 : c₁.pt ⟶ c₂.pt := h₁.desc (Cocone.mk _ (α ≫ c₂.ι))
  have hfac : ∀ k, c₁.ι.app k ≫ φ0 = α.app k ≫ c₂.ι.app k ≫ 𝟙 c₂.pt := fun k =>
    (h₁.fac (Cocone.mk _ (α ≫ c₂.ι)) k).trans (by simp)
  change PBA φ0
  refine PBA_of_exists fun E π _ => ⟨_, _, _, IsPullback.of_hasPullback π φ0, ?_⟩
  let β : PF π c₁ φ0 ⟶ PF π c₂ (𝟙 c₂.pt) :=
    { app k := mapPB π (α.app k) (hfac k)
      naturality k k' ψ := by
        apply pullback.hom_ext
        · simp only [PF, pullback.map, pullback.lift_fst, mapPB_fst, Category.assoc, Category.comp_id]
        · simp only [PF, pullback.map, Category.assoc]
          erw [mapPB_snd, pullback.lift_snd]
          erw [pullback.lift_snd_assoc, mapPB_snd_assoc]
          simp only [Category.assoc, α.naturality] }
  have hβ : ∀ k, anodyneExtensions (β.app k) := fun k =>
    hW _ (hα k) _ _ _ (isPullback_mapPB π (α.app k) (hfac k))
  let φ' : pullback π φ0 ⟶ pullback π (𝟙 c₂.pt) := mapPB π φ0 (Category.comp_id _).symm
  have hφ' : anodyneExtensions φ' := by
    apply MorphismProperty.colimitsOfShape_le (W := anodyneExtensions.{u}) (J := K)
    refine colimitsOfShape.mk' (PF π c₁ φ0) (PF π c₂ (𝟙 c₂.pt)) (PC π c₁ φ0) (PC π c₂ (𝟙 c₂.pt))
      (PC_isColimit π (c := c₁) φ0 h₁) (PC_isColimit π (c := c₂) (𝟙 c₂.pt) h₂) β hβ φ' (fun k => ?_)
    apply pullback.hom_ext
    · have l1 : (PC π c₁ φ0).ι.app k ≫ φ' ≫ pullback.fst π (𝟙 c₂.pt) = pullback.fst π (c₁.ι.app k ≫ φ0) :=
        (congrArg _ (mapPB_fst π φ0 _)).trans (PC_fst π c₁ φ0 k)
      have l2 : β.app k ≫ (PC π c₂ (𝟙 c₂.pt)).ι.app k ≫ pullback.fst π (𝟙 c₂.pt) =
          pullback.fst π (c₁.ι.app k ≫ φ0) :=
        (congrArg _ (PC_fst π c₂ (𝟙 c₂.pt) k)).trans (mapPB_fst π (α.app k) (hfac k))
      rw [Category.assoc, Category.assoc, l1, l2]
    · have l1 : (PC π c₁ φ0).ι.app k ≫ φ' ≫ pullback.snd π (𝟙 c₂.pt) =
          pullback.snd π (c₁.ι.app k ≫ φ0) ≫ c₁.ι.app k ≫ φ0 :=
        (congrArg _ (mapPB_snd π φ0 _)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ φ0) (PC_snd π c₁ φ0 k)).trans (Category.assoc _ _ _)))
      have l2 : β.app k ≫ (PC π c₂ (𝟙 c₂.pt)).ι.app k ≫ pullback.snd π (𝟙 c₂.pt) =
          pullback.snd π (c₁.ι.app k ≫ φ0) ≫ α.app k ≫ c₂.ι.app k :=
        (congrArg _ (PC_snd π c₂ (𝟙 c₂.pt) k)).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ c₂.ι.app k) (mapPB_snd π (α.app k) (hfac k))).trans (Category.assoc _ _ _)))
      rw [Category.assoc, Category.assoc, l1, l2]
      exact congrArg (pullback.snd π (c₁.ι.app k ≫ φ0) ≫ ·) ((hfac k).trans (by simp))
  have e : pullback.fst π φ0 = φ' ≫ pullback.fst π (𝟙 c₂.pt) := (mapPB_fst _ _ _).symm
  rw [e]
  exact anodyneExtensions.comp_mem _ _ hφ' (anodyneExtensions.of_isIso _)

end Colim

/-- **`PBA` is stable under `ℕ`-indexed transfinite compositions.** -/
lemma PBA_transfinite {W : MorphismProperty SSet.{u}} (hW : W ≤ PBA) {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : W.TransfiniteCompositionOfShape ℕ f) : PBA f := by
  rw [← h.fac]
  apply PBA_iso_comp h.isoBot.symm
  let c : Cocone h.F := Cocone.mk Y h.incl
  have hc : IsColimit c := h.isColimit
  change PBA (c.ι.app ⊥)
  refine PBA_of_exists fun E π _ => ⟨_, pullback.fst π (c.ι.app ⊥ ≫ 𝟙 Y), pullback.snd π (c.ι.app ⊥ ≫ 𝟙 Y),
    isPullback_canonical_of_eq π (Category.comp_id _), ?_⟩
  let T : anodyneExtensions.{u}.TransfiniteCompositionOfShape ℕ (PCι π c (𝟙 Y) ⊥) :=
    { F := PF π c (𝟙 Y)
      isoBot := Iso.refl _
      incl := (PC π c (𝟙 Y)).ι
      isColimit := PC_isColimit π (c := c) (𝟙 Y) hc
      fac := Category.id_comp _
      map_mem := fun n _ => hW _ (h.map_mem n (not_isMax n)) _ _ _ (isPullback_PF_map π c (𝟙 Y) _) }
  have hT : anodyneExtensions (PCι π c (𝟙 Y) ⊥) :=
    anodyneExtensions.transfiniteCompositionsOfShape_le ℕ _ ⟨T⟩
  have e : pullback.fst π (c.ι.app ⊥ ≫ 𝟙 Y) = PCι π c (𝟙 Y) ⊥ ≫ pullback.fst π (𝟙 Y) :=
    (PCι_fst π c (𝟙 Y) ⊥).symm
  rw [e]
  exact anodyneExtensions.comp_mem _ _ hT (anodyneExtensions.of_isIso _)

/-! ### Every anodyne extension is in `PBA` -/

lemma J_le_anodyne : J.{u} ≤ anodyneExtensions := by
  intro _ _ j hj _ _ p hp
  exact (modelCategoryQuillen.fibration_iff p).1 ((HomotopicalAlgebra.fibration_iff p).2 hp) _ hj

lemma coproducts_J_le_PBA : coproducts.{u} J.{u} ≤ PBA := by
  intro _ _ j hj
  obtain ⟨ι, hι⟩ := (coproducts_iff _ _).1 hj
  exact PBA_colimitsOfShape J_le_PBA hι

lemma pushouts_coproducts_J_le_PBA : (coproducts.{u} J.{u}).pushouts ≤ PBA := by
  rintro _ _ q ⟨A, B, j, f, g, hj, sq⟩
  have hja : anodyneExtensions j :=
    MorphismProperty.coproducts_le (W := anodyneExtensions.{u}) _ (coproducts_monotone J_le_anodyne _ hj)
  have : Mono j := anodyneExtensions_le_monomorphisms _ hja
  exact PBA_of_isPushout sq (coproducts_J_le_PBA _ hj)

/-- **Pullbacks of anodyne extensions along Kan fibrations are anodyne.** -/
theorem anodyne_le_PBA : anodyneExtensions.{u} ≤ PBA := by
  rw [anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape]
  rintro X Y f ⟨Z, W', g, r, ⟨hg⟩⟩
  exact PBA_of_retract r (PBA_transfinite pushouts_coproducts_J_le_PBA hg)

end RightProper

end StableAdams.SectionedFibrationClassification
