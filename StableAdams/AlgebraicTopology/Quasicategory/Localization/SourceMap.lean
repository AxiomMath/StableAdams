module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.RelativeWeakRetraction
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordinary source map `ℓ : N(C) ⟶ N_hc Q H(C, W)` of a relative category

For an arbitrary relative category `(C, W)` (`C : Type (max u v)`, `Category.{v}`):

* `nerveToH W`: the nerve of the forward-column functor `toH0 W : C ⥤ H(C, W)_0`;
* **`ell W = nerveToH ≫ nerveToCoherent ≫ N_hc(unit)` : `N(C) ⟶ L(C, W)`**, `ellv W X` its vertices;
* `ell_edge`, **`ell_isEquivEdge`**: `ℓ` sends every weak map to an equivalence edge;
* `ellv_eq_vt`: `ℓ X` is the vertex of the object `toQ X`;
* `LMap_ellv`: for a relative functor `F`, `L F (ℓ X) = ℓ (F X)`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocEq StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

section Source

variable {C : Type (max u v)} [Category.{v} C] (W : MorphismProperty C) [W.IsMultiplicative]

instance llQuasicategory : (LL W).Quasicategory := qcat_quasicategory (HCat W)

instance hcQuasicategory : (StableAdams.SectionedFibrationClassification.Binerve.hcNerve (QCat (HCat W))).Quasicategory :=
  qcat_quasicategory (HCat W)

/-- The nerve of the forward-column functor `toH0 : C ⥤ H(C, W)_0`. -/
def nerveToH : nerve C ⟶ nerve (HCat W) where
  app _ := TypeCat.ofHom fun x => x ⋙ toH0 W
  naturality _ _ _ := rfl

/-- **The ordinary source map `ℓ : N(C) ⟶ N_hc Q H(C, W)`.** -/
def ell : nerve C ⟶ LL W :=
  nerveToH W ≫ MappingComplexComponents.nerveToCoherent (HCat W) ≫ StableAdams.SectionedFibrationClassification.DiscreteHc.hcMap (unit (HCat W))

/-- The vertex `ℓ X`. -/
abbrev ellv (X : C) : (LL W) _⦋0⦌ := (ell W).app (op ⦋0⦌) (nerveEquiv.symm X)

lemma homEquiv'_hCatG {X Y : HCat W} (w : X ⟶ Y) :
    SimplicialCategory.homEquiv' X Y w = (w : RWord W 0 X Y) :=
  MappingComplexComponents.HammockDK.vert_hCat w

variable {W}

/-- **The edge `ℓ f`** is the coherent edge of the unit image of the forward column. -/
lemma ell_edge {X Y : C} (f : X ⟶ Y) :
    ((nerve.edgeMk f).map (ell W)).edge =
      (E ((SimplicialCategory.homEquiv' _ _).symm (qv (W := W) f))).edge := by
  refine nhc1_ext _ _ ?_ p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine Eq.trans ?_ (nTC_vertex _).symm
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    change ((unit (HCat W)).map X Y).app (op ⦋0⦌) ((((MappingComplexComponents.nerveToCoherent (HCat W)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f ⋙ toH0 W)).map t0 t1).app _ p01) = _
    rw [MappingComplexComponents.nerveToCoherent_map _ (show (⟨0⟩ : ULift.{max u v} (Fin 2)) ≤ ⟨1⟩ from Fin.zero_le _)]
    change ((unit (HCat W)).map X Y).app (op ⦋0⦌) (SimplicialCategory.homEquiv'
      (show HCat W from X) (show HCat W from Y) ((toH0 W).map f)) = _
    exact congrArg (fun t => ((unit (HCat W)).map (show HCat W from X)
      (show HCat W from Y)).app (op ⦋0⦌) t)
      (homEquiv'_hCatG W (X := (show HCat W from X)) (Y := (show HCat W from Y)) ((toH0 W).map f))

/-- **`ℓ` sends every weak map to an equivalence edge** of `N_hc Q H(C, W)`. -/
theorem ell_isEquivEdge {X Y : C} (f : X ⟶ Y) (hf : W f) :
    StableAdams.SectionedFibrationClassification.QCat.IsEquivEdge ((nerve.edgeMk f).map (ell W)) :=
  (StableAdams.SectionedFibrationClassification.QCat.isEquivEdge_congr _ _ (ell_edge f)).2 (isEquivEdge_E_qv f hf)

variable (W) in
/-- The vertex `ℓ X` has object `X`. -/
lemma ellv_vo (X : C) :
    StableAdams.SectionedFibrationClassification.CoherentMapRes.vo (O := QCat (HCat W)) (ellv W X) = toQ (show HCat W from X) :=
  rfl

variable (W) in
/-- `ℓ X` is the vertex of the object `toQ X`. -/
lemma ellv_eq_vt (X : C) : ellv W X = vt (toQ (show HCat W from X)) := by
  rw [← ellv_vo W X, CoherentNerveDwyerKanRecognition.vt_vo]

/-- `L F (ℓ X) = ℓ (F X)`. -/
lemma LMap_ellv {D : Type (max u v)} [Category.{v} D] {V : MorphismProperty D} [V.IsMultiplicative]
    (F : C ⥤ D) (hF : W ≤ V.inverseImage F) (X : C) :
    (LMap F hF).app (op ⦋0⦌) (ellv W X) = ellv V (F.obj X) := by
  rw [ellv_eq_vt W X, ellv_eq_vt V (F.obj X)]
  exact CoherentNerveDwyerKanRecognition.hcF_vt (qMap (enrichedMap F hF)) _

end Source

end StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap
