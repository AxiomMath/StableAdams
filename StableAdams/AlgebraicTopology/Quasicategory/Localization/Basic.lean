module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.ParameterPairing
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.SourceMapEquivalenceEdge
public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.TruncationPrism
import StableAdams.AlgebraicTopology.SimplicialNerve.EquivalenceEdgeComponentIso
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual entrywise localization `L = N_hc Q H(-)` of relative functors

For relative categories `(C, W)` (here `C : Type (max u v)`, `Category.{v}`, so that
`H(C, W)` is `SSet.{max u v}`-enriched with objects in the same universe) put
`L(C, W) = N_hc Q H(C, W)` and, for a relative functor `F`, `L F = N_hc(Q(H F))`
(`enrichedMap`, `qMap`, `CoherentNerveDwyerKanRecognition.hcF`):

* `LMap_comp`, `LMap_id`, `LMap_congr`: `L` is strictly functorial;
* `isIso_mk0_qv`: the unit image of the forward column of a marked arrow is invertible in
  `π₀ Q H(C, W)`;
* `qIncl_isDK`: `Q H(i₀) : Q H(C, W) ⥤ Q H(C × [1], W₁)` is a Dwyer–Kan equivalence — weak on
  every hom (`homMap_incl_weak`, through the truncation prism) and essentially surjective on
  components (`(c, 1) ≅ (c, 0)` by the forward column of `(1_c, 0 → 1)`);
* `LIncl_catEquiv`: hence `L i₀` is a categorical equivalence with a `J`-homotopy inverse.
-/

open CategoryTheory Quiver Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  SimplicialCategory

universe v u w

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0
  StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK

/-! ### Strict functoriality -/

section Functoriality

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {D : Type (max u v)} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]
  {E : Type (max u v)} [Category.{v} E] {U : MorphismProperty E} [U.IsMultiplicative]

variable (W) in
/-- **`L(C, W) = N_hc Q H(C, W)`**. -/
abbrev LL : SSet.{max u v} := SimplicialNerve (QCat (HCat W))

/-- **`L F = N_hc(Q(H F))`**, the actual entrywise localization of a relative functor. -/
abbrev LMap (F : C ⥤ D) (hF : W ≤ V.inverseImage F) : LL W ⟶ LL V :=
  CoherentNerveDwyerKanRecognition.hcF (qMap (enrichedMap F hF))

lemma enrichedMap_comp (F : C ⥤ D) (hF : W ≤ V.inverseImage F) (G : D ⥤ E)
    (hG : V ≤ U.inverseImage G) :
    enrichedMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) =
      (enrichedMap F hF).comp SSet (enrichedMap G hG) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    refine (Category.comp_id _).trans ?_
    ext n w
    exact RWord.map_map F hF G hG w

lemma enrichedMap_id : enrichedMap (𝟭 C) (fun _ _ _ h => h : W ≤ W.inverseImage (𝟭 C)) =
    EnrichedFunctor.id SSet (HCat W) :=
  EnrichedFunctor.ext _ (fun _ => rfl) fun X Y => by
    refine (Category.comp_id _).trans ?_
    ext n w
    exact RWord.map_id w

lemma hcMap_comp' {A B B' : Type w} [Category.{w} A] [SimplicialCategory A]
    [Category.{w} B] [SimplicialCategory B] [Category.{w} B'] [SimplicialCategory B']
    (F : EnrichedFunctor SSet A B) (G : EnrichedFunctor SSet B B') :
    CoherentNerveDwyerKanRecognition.hcF (F.comp SSet G) = CoherentNerveDwyerKanRecognition.hcF F ≫ CoherentNerveDwyerKanRecognition.hcF G := by
  ext K H
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.assoc _ _ _).symm

lemma hcMap_id' {A : Type w} [Category.{w} A] [SimplicialCategory A] :
    CoherentNerveDwyerKanRecognition.hcF (EnrichedFunctor.id SSet A) = 𝟙 _ := by
  ext K H
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ =>
    (Category.comp_id _).trans (Category.comp_id _)

/-- **`L(F ⋙ G) = L F ≫ L G`.** -/
theorem LMap_comp (F : C ⥤ D) (hF : W ≤ V.inverseImage F) (G : D ⥤ E) (hG : V ≤ U.inverseImage G) :
    LMap (F ⋙ G) (fun _ _ _ h => hG _ (hF _ h)) = LMap F hF ≫ LMap G hG :=
  (congrArg (fun K => CoherentNerveDwyerKanRecognition.hcF (qMap K)) (enrichedMap_comp F hF G hG)).trans
    ((congrArg CoherentNerveDwyerKanRecognition.hcF (qMap_comp _ _)).trans (hcMap_comp' _ _))

/-- **`L 1 = 1`.** -/
theorem LMap_id : LMap (𝟭 C) (fun _ _ _ h => h : W ≤ W.inverseImage (𝟭 C)) = 𝟙 (LL W) :=
  (congrArg (fun K => CoherentNerveDwyerKanRecognition.hcF (qMap K)) enrichedMap_id).trans
    ((congrArg CoherentNerveDwyerKanRecognition.hcF qMap_id).trans hcMap_id')

lemma LMap_congr {F F' : C ⥤ D} (h : F = F') (hF : W ≤ V.inverseImage F)
    (hF' : W ≤ V.inverseImage F') : LMap F hF = LMap F' hF' := by
  subst h; rfl

end Functoriality

/-! ### `Q` preserves weak equivalences (generic universe) -/

theorem qo_weak' {K K' : SSet.{u}} (f : K ⟶ K') (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (ProperModelDerivedPullback.Qo.map f) := by
  have h1 := η_weak K
  have h2 : SSetW.IsWeakEquivalence (η.app K ≫ ProperModelDerivedPullback.Qo.map f) := by
    rw [← η.naturality f]
    exact hf.comp (η_weak K')
  exact SSetW.IsWeakEquivalence.of_comp_right h1 h2

/-! ### Forward columns of marked arrows are invertible in `π₀ Q H` -/

section Pi0

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- The unit vertex of the forward column of `f`. -/
abbrev qv {X Y : C} (f : X ⟶ Y) :
    (sHom ((unit (HCat W)).obj (show HCat W from X)) ((unit (HCat W)).obj (show HCat W from Y)) :
      SSet.{max u v}) _⦋0⦌ :=
  ((unit (HCat W)).map (show HCat W from X) (show HCat W from Y)).app (op ⦋0⦌) (fw (W := W) f)

/-- The coherent edge of the unit image of the forward column of a marked arrow is an equivalence
edge. -/
theorem isEquivEdge_E_qv {X Y : C} (f : X ⟶ Y) (hf : W f) :
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge (E ((SimplicialCategory.homEquiv' _ _).symm (qv (W := W) f))) := by
  let F := unit (HCat W)
  let a' : HCat W := (show HCat W from X)
  let b' : HCat W := (show HCat W from Y)
  let v' : (sHom (F.obj b') (F.obj a') : SSet.{max u v}) _⦋0⦌ :=
    (F.map b' a').app (op ⦋0⦌) (bw (W := W) f hf)
  have hL : Joined (vid a')
      (vcomp (show (sHom a' b' : SSet.{max u v}) _⦋0⦌ from fw (W := W) f)
        (show (sHom b' a' : SSet.{max u v}) _⦋0⦌ from bw f hf)) :=
    ⟨edgeL f hf, edgeL_zero f hf, edgeL_one f hf⟩
  have hR : Joined
      (vcomp (show (sHom b' a' : SSet.{max u v}) _⦋0⦌ from bw f hf)
        (show (sHom a' b' : SSet.{max u v}) _⦋0⦌ from fw (W := W) f)) (vid b') :=
    ⟨edgeR f hf, edgeR_zero f hf, edgeR_one f hf⟩
  refine isEquivEdge_of_joined (qv f) v' ?_ ?_
  · have h := hL.map (F.map a' a')
    rw [ef_vid, ef_vcomp] at h
    exact h.symm
  · have h := hR.map (F.map b' b')
    rw [ef_vid, ef_vcomp] at h
    exact h

/-- **The unit image of the forward column of a marked arrow is invertible in `π₀ Q H(C, W)`.** -/
theorem isIso_mk0_qv {X Y : C} (f : X ⟶ Y) (hf : W f) : IsIso (mk0 (qv (W := W) f)) :=
  (CoherentNerveDwyerKanRecognition.isIso_mk0_iff_isEquivEdge (C := QCat (HCat W)) (qv f)).2 (isEquivEdge_E_qv f hf)

end Pi0

/-! ### `Q H(i₀)` is a Dwyer–Kan equivalence -/

section Cyl

variable {C : Type (max u v)} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- `Q H(i₀) : Q H(C, W) ⥤ Q H(C × [1], W₁)`. -/
abbrev qIncl : EnrichedFunctor SSet.{max u v} (QCat (HCat W)) (QCat (HCat (WFst W))) :=
  qMap (enrichedMap (incl 0) (incl_rel 0))

theorem qIncl_weak (a b : QCat (HCat W)) : SSetW.IsWeakEquivalence ((qIncl (W := W)).map a b) :=
  qo_weak' _ (homMap_incl_weak (C := C) (show C from a) (show C from b)).1

/-- The forward column of `(1_c, 0 → 1)`. -/
abbrev cylArrow (c : C) : ((c, 0) : C × Fin 2) ⟶ (c, 1) := (𝟙 c, homOfLE (show (0 : Fin 2) ≤ 1 by decide))

/-- **`Q H(i₀)` is a Dwyer–Kan equivalence.** -/
theorem qIncl_isDK : IsDKEquivalence (qIncl (W := W)) := by
  refine ⟨qIncl_weak, pi0Map_full qIncl_weak, pi0Map_faithful qIncl_weak, ⟨?_⟩⟩
  rintro ⟨c, l⟩
  have hl : l = 0 ∨ l = 1 := by omega
  rcases hl with rfl | rfl
  · exact ⟨toPi0 (toQ (show HCat W from c)), ⟨Iso.refl _⟩⟩
  · exact ⟨toPi0 (toQ (show HCat W from c)),
      ⟨@asIso (Pi0 (QCat (HCat (WFst W)))) _ _ _ (mk0 (O := QCat (HCat (WFst W)))
        (qv (W := WFst W) (cylArrow c))) (isIso_mk0_qv _ (W.id_mem c))⟩⟩

/-- **`L i₀ : L(C, W) ⟶ L(C × [1], W₁)` is a categorical equivalence**, with a `J`-homotopy
inverse. -/
theorem LIncl_catEquiv :
    StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (LMap (incl 0) (incl_rel (W := W) 0)) ∧
      StableAdams.SectionedFibrationClassification.CET.T2 (LMap (incl 0) (incl_rel (W := W) 0)) :=
  CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ qIncl_isDK

end Cyl

end StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
