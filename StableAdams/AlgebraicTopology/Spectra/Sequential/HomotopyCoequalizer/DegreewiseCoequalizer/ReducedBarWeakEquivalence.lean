module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Diagonal
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReducedLevel
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Diagonal
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.ReducedBarFixedDegree
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.ReducedBarFixedDegree

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof
open WalkingParallelPair WalkingParallelPairHom

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray

open private points sectionMap from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.ReducedLevel
open private bisToPoint constBisMap from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Diagonal
open private pointedLabel pointSimplex pointSimplex_eq quotientIn quotientPoint dropIndex from
  StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.DegreewiseCoequalizer.ReducedBarFixedDegree

private abbrev atDegree (v : SimplexCategoryᵒᵖ) : PtSSet.{u} ⥤ Pointed.{u} :=
  (evaluation _ _).obj v

private abbrev atCoefficient (v : SimplexCategoryᵒᵖ) : SSet.{u} ⥤ Type u :=
  (evaluation _ _).obj v

private abbrev coefficientRow (v : SimplexCategoryᵒᵖ) : BisSet.{u} ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj (atCoefficient v)

private abbrev liftedPair (F : WalkingParallelPair ⥤ PtSSet.{u}) :
    DegreeIndex.{u} ⥤ PtSSet.{u} := AsSmall.down ⋙ F

private abbrev degreeFunctor (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :=
  F ⋙ atDegree v

private abbrev leftDegree (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :=
  (degreeFunctor F v).map left

private abbrev rightDegree (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :=
  (degreeFunctor F v).map right


private def rowCoefficientsIso (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :
    (liftedPair F ⋙ PtSSet.toSSet) ⋙ atCoefficient v ≅
      largeDegreePairTypes (leftDegree F v) (rightDegree F v) :=
  ((Functor.whiskeringLeft _ _ _).obj AsSmall.down).mapIso
    (parallelPair.ext (Iso.refl _) (Iso.refl _) (by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl) (by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      rfl) :
      (F ⋙ PtSSet.toSSet) ⋙ atCoefficient v ≅
        degreePairTypes (leftDegree F v) (rightDegree F v))

private def barDMapIso {I : Type u} [SmallCategory I] {G H : I ⥤ Type u} (e : G ≅ H) :
    barD G ≅ barD H where
  hom := barDMap e.hom
  inv := barDMap e.inv
  hom_inv_id := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (⟨x.1, e.inv.app _ (e.hom.app _ x.2)⟩ : (barD G).obj m) = x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change e.inv.app (x.1.obj 0) (e.hom.app (x.1.obj 0) x.2) = x.2
    exact ConcreteCategory.congr_hom (e.hom_inv_id_app (x.1.obj 0)) x.2
  inv_hom_id := by
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (⟨x.1, e.hom.app _ (e.inv.app _ x.2)⟩ : (barD H).obj m) = x
    refine Sigma.ext rfl (heq_of_eq ?_)
    change e.hom.app (x.1.obj 0) (e.inv.app (x.1.obj 0) x.2) = x.2
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app (x.1.obj 0)) x.2

private def barRowIso (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :
    (coefficientRow v).obj (bar (liftedPair F ⋙ PtSSet.toSSet)) ≅
      barD (largeDegreePairTypes (leftDegree F v) (rightDegree F v)) :=
  barDMapIso (rowCoefficientsIso F v)

private def degreePointRowIso (v : SimplexCategoryᵒᵖ) :
    (Δ[0] : SSet.{u}) ≅ (coefficientRow v).obj (cIn (Δ[0] : SSet.{u})) :=
  NatIso.ofComponents (fun m => Equiv.toIso
    { toFun := fun _ => pointSimplex.{u} v
      invFun := fun _ => pointSimplex.{u} m
      left_inv := fun x => pointSimplex_eq m _ x
      right_inv := fun x => pointSimplex_eq v _ x }) (fun _ => rfl)

private theorem degreeSectionSquare (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :
    twoArrowDegreeSection (leftDegree F v) (rightDegree F v) v ≫ (barRowIso F v).inv =
      (coefficientRow v).map (bisBaseSection (liftedPair F)) := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine Sigma.ext rfl (heq_of_eq ?_)
  have hv (i : DegreeIndex.{u}) :
      (rowCoefficientsIso F v).inv.app i (pointedLabel (leftDegree F v) (rightDegree F v) ((AsSmall.down : DegreeIndex.{u} ⥤ WalkingParallelPair).obj i)) =
        (((liftedPair F).obj i).obj v).point := by
    obtain ⟨i⟩ := i
    cases i <;> rfl
  exact hv (x.1.obj 0)

private theorem degreePointSquare (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :
    toPt (barD (Functor.const _ |>.obj ((Δ[0] : SSet.{u}).obj v))) ≫ (degreePointRowIso v).hom =
      (coefficientRow v).map (bisBasePoint (liftedPair F)) := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact pointSimplex_eq v _ _

private def reducedDegreeToRowIso (F : WalkingParallelPair ⥤ PtSSet.{u}) (v : SimplexCategoryᵒᵖ) :
    twoArrowReducedDegree (leftDegree F v) (rightDegree F v) v ≅
      (coefficientRow v).obj (reducedBarBis (liftedPair F)) :=
  asIso (pushout.map
    (twoArrowDegreeSection (leftDegree F v) (rightDegree F v) v) (toPt _)
    ((coefficientRow v).map (bisBaseSection (liftedPair F)))
    ((coefficientRow v).map (bisBasePoint (liftedPair F)))
    (barRowIso F v).inv (degreePointRowIso v).hom (𝟙 _)
    (by rw [Category.id_comp, degreeSectionSquare])
    (by rw [Category.id_comp, degreePointSquare])) ≪≫
  PreservesPushout.iso (coefficientRow v) (bisBaseSection (liftedPair F)) (bisBasePoint (liftedPair F))

private theorem reducedDegreeToRowIso_inl (F : WalkingParallelPair ⥤ PtSSet.{u})
    (v : SimplexCategoryᵒᵖ) :
    quotientIn (leftDegree F v) (rightDegree F v) v ≫ (reducedDegreeToRowIso F v).hom =
      (barRowIso F v).inv ≫ (coefficientRow v).map
        (pushout.inl (bisBaseSection (liftedPair F)) (bisBasePoint (liftedPair F))) := by
  unfold reducedDegreeToRowIso
  simp only [Iso.trans_hom, Category.assoc, asIso_hom, quotientIn, pushout.map, pushout.inl_desc_assoc]
  rw [PreservesPushout.inl_iso_hom]

private theorem reducedDegreeToRowIso_inr (F : WalkingParallelPair ⥤ PtSSet.{u})
    (v : SimplexCategoryᵒᵖ) :
    quotientPoint (leftDegree F v) (rightDegree F v) v ≫ (reducedDegreeToRowIso F v).hom =
      (degreePointRowIso v).hom ≫ (coefficientRow v).map
        (pushout.inr (bisBaseSection (liftedPair F)) (bisBasePoint (liftedPair F))) := by
  unfold reducedDegreeToRowIso
  simp only [Iso.trans_hom, Category.assoc, asIso_hom, quotientPoint, pushout.map, pushout.inr_desc_assoc]
  rw [PreservesPushout.inr_iso_hom]

private abbrev innerConstIso (_v : SimplexCategoryᵒᵖ) {P Q : Pointed.{u}} (e : P ≅ Q) :
    (Functor.const SimplexCategoryᵒᵖ).obj (Pointed.X P) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (Pointed.X Q) :=
  (Functor.const SimplexCategoryᵒᵖ).mapIso ((forget Pointed).mapIso e)

private theorem coefficientRow_aug_square (F : WalkingParallelPair ⥤ PtSSet.{u})
    (c : Cocone F) (v : SimplexCategoryᵒᵖ)
    (h : PairImagesDisjoint (leftDegree F v) (rightDegree F v))
    (e : c.pt.obj v ≅ degreeCoequalizerPoint (leftDegree F v) (rightDegree F v))
    (he : (c.ι.app one).app v ≫ e.hom =
      degreeCoequalizerProjection (leftDegree F v) (rightDegree F v) h) :
    (reducedDegreeToRowIso F v).hom ≫
      (coefficientRow v).map (reducedBarCoconeBis (c.whisker (AsSmall.down : DegreeIndex.{u} ⥤ _))) ≫
        (innerConstIso v e).hom =
      twoArrowReducedDegreeAug (leftDegree F v) (rightDegree F v) v h := by
  apply pushout.hom_ext
  · rw [← Category.assoc, ← Category.assoc, reducedDegreeToRowIso_inl, Category.assoc,
      Category.assoc]
    erw [← Functor.map_comp_assoc, reducedBarCoconeBis, pushout.inl_desc]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have hx := twoArrowReducedDegreeAug_cell (leftDegree F v) (rightDegree F v) v h m x
    have label (i : DegreeIndex.{u})
        (z : (largeDegreePairTypes (leftDegree F v) (rightDegree F v)).obj i) :
        degreeElementLabel _ _ h ((dropIndex _ _).obj
            ((largeDegreePairTypes (leftDegree F v) (rightDegree F v)).elementsMk i z)) =
          e.hom.toFun (((c.ι.app ((AsSmall.down : DegreeIndex.{u} ⥤ WalkingParallelPair).obj i)).app v).toFun
            ((rowCoefficientsIso F v).inv.app i z)) := by
      obtain ⟨i⟩ := i
      cases i with
      | zero =>
        change Sum.inl z = e.hom.toFun (((c.ι.app zero).app v).toFun z)
        have hc := congrFun (congrArg Pointed.Hom.toFun
          (NatTrans.congr_app (c.w (left : zero ⟶ one)) v)) z
        rw [show ((c.ι.app zero).app v).toFun z =
          ((c.ι.app one).app v).toFun ((leftDegree F v).toFun z) from hc.symm]
        exact (degreeCoequalizerProjection_left _ _ h z).symm.trans
          (congrFun (congrArg Pointed.Hom.toFun he) ((leftDegree F v).toFun z)).symm
      | one => exact (congrFun (congrArg Pointed.Hom.toFun he) z).symm
    exact (label (x.1.obj 0) x.2).symm.trans hx.symm
  · rw [← Category.assoc, ← Category.assoc, reducedDegreeToRowIso_inr, Category.assoc,
      Category.assoc]
    erw [← Functor.map_comp_assoc, reducedBarCoconeBis, pushout.inr_desc]
    refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact e.hom.map_point.trans
      (twoArrowReducedDegreeAug_point (leftDegree F v) (rightDegree F v) v h m x).symm

/-- A pointed cocone has weak reduced bar augmentation if at each
coefficient degree its apex is the pointed coequalizer normal form. -/
theorem twoArrowReducedBarCocone_weak (F : WalkingParallelPair ⥤ PtSSet.{u}) (c : Cocone F)
    (h : ∀ v, PairImagesDisjoint (leftDegree F v) (rightDegree F v))
    (e : ∀ v, c.pt.obj v ≅ degreeCoequalizerPoint (leftDegree F v) (rightDegree F v))
    (he : ∀ v, (c.ι.app one).app v ≫ (e v).hom =
      degreeCoequalizerProjection (leftDegree F v) (rightDegree F v) (h v)) :
    SSetW.IsWeakEquivalence (reducedBarCoconeDiag
      (c.whisker (AsSmall.down : DegreeIndex.{u} ⥤ _))) := by
  have hb : SSetW.IsWeakEquivalence (Bisimplicial.diag.map
      (reducedBarCoconeBis (c.whisker (AsSmall.down : DegreeIndex.{u} ⥤ _)))) := by
    apply Diagonal.diag_weakEquivalence_of_levelwise_inner
    intro v
    change SSetW.IsWeakEquivalence ((coefficientRow v).map _)
    have sq := coefficientRow_aug_square F c v (h v) (e v) (he v)
    have weak := twoArrowReducedDegreeAug_weak (leftDegree F v) (rightDegree F v) v (h v)
    rw [← sq] at weak
    apply SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso (innerConstIso v (e v)).hom)
    exact SSetW.IsWeakEquivalence.of_comp_right
      (SSetW.isWeakEquivalence_of_isIso (reducedDegreeToRowIso F v).hom) weak
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hb.comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
