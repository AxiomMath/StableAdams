module

public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentFunctor
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeFunctor
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.InverseHomotopy
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeRetraction
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative weak retractions induce Dwyer–Kan equivalences of hammock categories


* `weak_iff_of_marked`: for a marked transformation `α : S ⇒ T` of relative endofunctors,
  `H(S)` is weak on the hom `(X, Y)` iff `H(T)` is (prism homotopy, the marked-arrow
  pre/postcomposition weak equivalences, two-out-of-three);
* `Zig W S T`: `S` and `T` are connected by a finite zigzag of marked natural transformations of
  relative endofunctors (`Relation.EqvGen` of one marked transformation in either direction);
* `weak_homMap_of_zig`: a zigzag from `S` to `𝟭` makes every `H(S)` weak;
* `weak_homMap_left`: if `F ⋙ G ∼ 𝟭` and `G ⋙ F ∼ 𝟭`, every `H(F)` is weak (two-out-of-six);
* `hFun F hF : HCat W ⥤ HCat W'`, the ordinary (vertex) functor, and `pi0H F hF` the induced
  functor of component categories `π₀ H(C,W) ⥤ π₀ H(D,W')`;
* `isIso_toPi0_fw`: a marked arrow becomes invertible in `π₀ H(C,W)`;
* `hammock_relative_weak_retraction_equivalence`: under the zigzag hypotheses `H(F)` and `H(G)` are
  weak on all mapping simplicial sets and `π₀ H(F)`, `π₀ H(G)` are equivalences of categories.

Only ordinary relative data are used.
-/

open CategoryTheory Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.HammockDK

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.LeafCollapse StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-! ### Marked transformations and zigzags -/

/-- **A marked transformation transports weakness of the hammock maps.** -/
theorem weak_iff_of_marked {S T : C ⥤ C} (hS : W ≤ W.inverseImage S)
    (hT : W ≤ W.inverseImage T) (α : S ⟶ T) (hα : ∀ X, W (α.app X)) (X Y : C) :
    SSetW.IsWeakEquivalence (homMap S hS X Y) ↔ SSetW.IsWeakEquivalence (homMap T hT X Y) := by
  have h := prism_homotopic α hS hT hα X Y
  have hpost : SSetW.IsWeakEquivalence (post (fw (α.app Y)) (S.obj X)) :=
    isWeakEquivalence_post_fw _ (hα Y) _
  have hpre : SSetW.IsWeakEquivalence (pre (fw (α.app X)) (T.obj Y)) :=
    isWeakEquivalence_pre_fw _ (hα X) _
  constructor
  · intro hw
    have h1 : SSetW.IsWeakEquivalence (homMap S hS X Y ≫ post (fw (α.app Y)) (S.obj X)) :=
      hw.comp hpost
    exact SSetW.IsWeakEquivalence.of_comp_left hpre (IsWeakHomotopyEquivalence.of_homotopic h h1)
  · intro hw
    have h1 : SSetW.IsWeakEquivalence (homMap T hT X Y ≫ pre (fw (α.app X)) (T.obj Y)) :=
      hw.comp hpre
    exact SSetW.IsWeakEquivalence.of_comp_left hpost
      (IsWeakHomotopyEquivalence.of_homotopic h.symm h1)

variable (W) in
/-- One marked natural transformation between relative endofunctors. -/
def MarkedStep (S T : C ⥤ C) : Prop :=
  ∃ (_ : W ≤ W.inverseImage S) (_ : W ≤ W.inverseImage T) (α : S ⟶ T), ∀ X, W (α.app X)

variable (W) in
/-- **A finite zigzag of marked natural transformations** of relative endofunctors. -/
def Zig (S T : C ⥤ C) : Prop := Relation.EqvGen (MarkedStep W) S T

variable (W) in
/-- Every hammock map of `S` is weak. -/
def AllWeak (S : C ⥤ C) : Prop :=
  ∃ hS : W ≤ W.inverseImage S, ∀ X Y : C, SSetW.IsWeakEquivalence (homMap S hS X Y)

lemma allWeak_iff_of_step {S T : C ⥤ C} (h : MarkedStep W S T) : AllWeak W S ↔ AllWeak W T := by
  obtain ⟨hS, hT, α, hα⟩ := h
  exact ⟨fun ⟨_, h⟩ => ⟨hT, fun X Y => (weak_iff_of_marked hS hT α hα X Y).1 (h X Y)⟩,
    fun ⟨_, h⟩ => ⟨hS, fun X Y => (weak_iff_of_marked hS hT α hα X Y).2 (h X Y)⟩⟩

lemma allWeak_iff_of_zig {S T : C ⥤ C} (h : Zig W S T) : AllWeak W S ↔ AllWeak W T := by
  induction h with
  | rel _ _ h => exact allWeak_iff_of_step h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **A zigzag to the identity makes every hammock map weak.** -/
theorem weak_homMap_of_zig {S : C ⥤ C} (hS : W ≤ W.inverseImage S) (h : Zig W S (𝟭 C))
    (X Y : C) : SSetW.IsWeakEquivalence (homMap S hS X Y) := by
  obtain ⟨_, hw⟩ := (allWeak_iff_of_zig h).2
    ⟨fun _ _ _ h => h, fun X Y => weak_homMap_of_eq_id _ rfl X Y⟩
  exact hw X Y

/-! ### Retraction data -/

variable {D : Type u} [Category.{v} D] {W' : MorphismProperty D} [W'.IsMultiplicative]
  (F : C ⥤ D) (hF : W ≤ W'.inverseImage F) (G : D ⥤ C) (hG : W' ≤ W.inverseImage G)

include hG in
/-- **Two-out-of-six**: zigzags `F ⋙ G ∼ 𝟭` and `G ⋙ F ∼ 𝟭` make every `H(F)` weak. -/
theorem weak_homMap_left (h₁ : Zig W (F ⋙ G) (𝟭 C)) (h₂ : Zig W' (G ⋙ F) (𝟭 D)) (X Y : C) :
    SSetW.IsWeakEquivalence (homMap F hF X Y) := by
  refine weak_of_comp_of_comp (g := homMap G hG (F.obj X) (F.obj Y))
    (h := homMap F hF (G.obj (F.obj X)) (G.obj (F.obj Y))) ?_ ?_
  · rw [homMap_comp_eq F hF G hG]
    exact weak_homMap_of_zig _ h₁ X Y
  · rw [homMap_comp_eq G hG F hF]
    exact weak_homMap_of_zig _ h₂ _ _

/-! ### Component categories -/

/-- The vertex (width-`0`) functor `H(C,W)_0 ⥤ H(D,W')_0` of a relative functor. -/
noncomputable def hFun : HCat W ⥤ HCat W' where
  obj X := F.obj X
  map w := RWord.map F hF w
  map_id X := RWord.map_nil F hF (q := 0) X
  map_comp w w' := RWord.map_comp F hF w w'

lemma eHomEquiv_homMap {X Y : HCat W} (w : X ⟶ Y) :
    eHomEquiv SSet.{max u v} w ≫ homMap F hF X Y =
      eHomEquiv SSet.{max u v} ((hFun F hF).map w) := by
  apply (SSet.unitHomEquiv _).injective
  change RWord.map F hF (RWord.restrict _ w) = RWord.restrict _ (RWord.map F hF w)
  exact (RWord.map_restrict F hF _ w).symm

/-- **The functor `π₀ H(F) : π₀ H(C,W) ⥤ π₀ H(D,W')`.** -/
noncomputable abbrev pi0H : Pi0 (HCat W) ⥤ Pi0 (HCat W') :=
  pi0Functor (hFun F hF) (homMap F hF) (eHomEquiv_homMap F hF)

/-- The vertex of a width-`0` word is the word itself. -/
lemma vert_hCat {X Y : HCat W} (w : X ⟶ Y) : vert w = (w : RWord W 0 X Y) := by
  change RWord.restrict _ w = w
  rw [show SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0 = 𝟙 _ from
    by ext : 3; exact Subsingleton.elim _ _]
  exact RWord.restrict_id w

lemma edgeRel_of_word {X Y : HCat W} (e : RWord W 1 X Y) (f g : X ⟶ Y)
    (hf : e.restrict (SimplexCategory.δ 1) = f) (hg : e.restrict (SimplexCategory.δ 0) = g) :
    edgeRel f g := by
  rw [edgeRel_iff, vert_hCat, vert_hCat]
  exact ⟨SSet.Edge.mk (X := hom W X Y) e hf hg⟩

variable (W) in
/-- An object of `C` as an object of `H(C,W)`. -/
abbrev toH (X : C) : HCat W := X

/-- The forward column as an arrow of `H(C,W)_0`. -/
noncomputable abbrev fwH {X Y : C} (w : X ⟶ Y) : toH W X ⟶ toH W Y := fw w

/-- The backward column as an arrow of `H(C,W)_0`. -/
noncomputable abbrev bwH {X Y : C} (w : X ⟶ Y) (hw : W w) : toH W Y ⟶ toH W X := bw w hw

/-- **A marked arrow becomes invertible in `π₀ H(C,W)`** (with inverse its backward column). -/
theorem isIso_toPi0_fw {X Y : C} (w : X ⟶ Y) (hw : W w) :
    IsIso ((toPi0 (C := HCat W)).map (fwH (W := W) w)) := by
  refine ⟨⟨toPi0.map (bwH w hw), ?_, ?_⟩⟩
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact (CategoryTheory.Quotient.sound _
      (edgeRel_of_word (edgeL w hw) (𝟙 _) _ (edgeL_zero w hw) (edgeL_one w hw))).symm
  · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact CategoryTheory.Quotient.sound _
      (edgeRel_of_word (edgeR w hw) _ (𝟙 _) (edgeR_zero w hw) (edgeR_one w hw))

/-- Zigzag-connected endofunctors are objectwise isomorphic in `π₀ H`. -/
theorem nonempty_iso_of_zig {S T : C ⥤ C} (h : Zig W S T) (X : C) :
    Nonempty ((toPi0 (C := HCat W)).obj (toH W (S.obj X)) ≅ toPi0.obj (toH W (T.obj X))) := by
  induction h with
  | rel S T h =>
    obtain ⟨_, _, α, hα⟩ := h
    have := isIso_toPi0_fw (α.app X) (hα X)
    exact ⟨asIso (toPi0.map (fwH (W := W) (α.app X)))⟩
  | refl => exact ⟨Iso.refl _⟩
  | symm _ _ _ ih => exact ⟨ih.some.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩

include hG in
/-- **`π₀ H(F)` is an equivalence of component categories.** -/
theorem pi0H_isEquivalence (h₁ : Zig W (F ⋙ G) (𝟭 C)) (h₂ : Zig W' (G ⋙ F) (𝟭 D)) :
    (pi0H F hF).IsEquivalence := by
  have hw := weak_homMap_left F hF G hG h₁ h₂
  have := pi0Functor_faithful (hFun F hF) (homMap F hF) (eHomEquiv_homMap F hF) hw
  have := pi0Functor_full (hFun F hF) (homMap F hF) (eHomEquiv_homMap F hF) hw
  have : (pi0H F hF).EssSurj := ⟨fun Y => by
    obtain ⟨Y⟩ := Y
    exact ⟨toPi0.obj (toH W (G.obj Y)), ⟨(nonempty_iso_of_zig h₂ Y).some⟩⟩⟩
  exact {}

include hG in
/-- For relative functors `F`, `G` with
`F ⋙ G` and `G ⋙ F` connected to the identities by finite zigzags of natural transformations with
marked components, `H(F)` and `H(G)` are Dwyer–Kan equivalences: weak equivalences on every
mapping simplicial set and equivalences of component categories. -/
theorem hammock_relative_weak_retraction_equivalence
    (h₁ : Zig W (F ⋙ G) (𝟭 C)) (h₂ : Zig W' (G ⋙ F) (𝟭 D)) :
    (∀ X Y : C, SSetW.IsWeakEquivalence (homMap F hF X Y)) ∧
    (∀ X Y : D, SSetW.IsWeakEquivalence (homMap G hG X Y)) ∧
    (pi0H F hF).IsEquivalence ∧ (pi0H G hG).IsEquivalence :=
  ⟨weak_homMap_left F hF G hG h₁ h₂, weak_homMap_left G hG F hF h₂ h₁,
    pi0H_isEquivalence F hF G hG h₁ h₂, pi0H_isEquivalence G hG F hF h₂ h₁⟩

end StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.HammockDK
