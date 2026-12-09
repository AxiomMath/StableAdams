module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.RankGrade.Inclusion
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.StabilizationHom
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.MonoidBar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

private abbrev diag (T : SimplexCategoryᵒᵖ ⥤ SSet.{1}) :=
  (𝟭 SimplexCategoryᵒᵖ).prod' (𝟭 SimplexCategoryᵒᵖ) ⋙ Functor.uncurry.obj T

private def evalEdge (T : SimplexCategoryᵒᵖ ⥤ SSet.{1}) :
    T.obj (op ⦋1⦌) ⊗ Δ[1] ⟶ diag T where
  app K := TypeCat.ofHom fun s => (T.map (SSet.stdSimplex.objEquiv s.2).op).app K s.1
  naturality K L g := by
    apply ConcreteCategory.hom_ext
    intro s
    let t := (SSet.stdSimplex.objEquiv s.2).op
    change (T.map (t ≫ g)).app L ((T.obj (op ⦋1⦌)).map g s.1) =
      (T.obj L).map g ((T.map g).app K ((T.map t).app K s.1))
    rw [Functor.map_comp]
    exact (NatTrans.naturality_apply (T.map t ≫ T.map g) g s.1)

variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev M := SM X k
private abbrev action := selfEqRankMonoidAction X k
private abbrev C := (action X k).actionCat

private def edgeChart : TopCat.of (M X k) ⟶ (C X k).internalNerve.obj (op ⦋1⦌) :=
  TopCat.ofHom ⟨fun f => ((action X k).levelHomeomorph 1).symm (PUnit.unit, fun _ => f),
    ((action X k).levelHomeomorph 1).symm.continuous.comp
      (continuous_toKSpace_of_cg (continuous_const.prodMk (continuous_pi fun _ => continuous_id)))⟩

def selfEqRankMonoidBarEdgeFamily :
    TopCat.toSSet.obj (TopCat.of (M X k)) ⊗ Δ[1] ⟶ (C X k).singNerve :=
  (TopCat.toSSet.map (edgeChart X k) ▷ Δ[1]) ≫ evalEdge (C X k).singBisimplicial

private theorem edge_const {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (j : Fin 2) (h : ∀ i, α.toOrderHom i = j)
    (f : M X k) : (C X k).levelMap α (edgeChart X k f) = (C X k).constString PUnit.unit n := by
  change (SimplexCategory.toCat.map α).toFunctor ⋙ _ = _
  have he : (SimplexCategory.toCat.map α).toFunctor = (Functor.const (Fin (n+1))).obj j :=
    CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim (α := ULift (PLift _)) _ _
  rw [he]
  refine CategoryTheory.Functor.ext (F := (Functor.const (Fin (n+1))).obj j ⋙ edgeChart X k f)
    (G := (C X k).constString PUnit.unit n) (fun _ => rfl) ?_
  intro i l g
  change (edgeChart X k f).map (𝟙 j) = eqToHom _ ≫ 𝟙 _ ≫ eqToHom _
  refine ((edgeChart X k f).map_id j).trans ?_
  exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.id_comp _).symm)

private abbrev vertex := (C X k).singBase PUnit.unit (op ⦋0⦌)

private theorem edge_value {K : SimplexCategoryᵒᵖ} (s : (TopCat.toSSet.obj (TopCat.of (M X k))).obj K)
    (α : (Δ[1] : SSet.{1}).obj K) (j : Fin 2) (h : ∀ i, (SSet.stdSimplex.objEquiv α).toOrderHom i = j) :
    (selfEqRankMonoidBarEdgeFamily X k).app K (s, α) =
      (SSet.const (X := TopCat.toSSet.obj (TopCat.of (M X k))) (vertex X k)).app K s := by
  apply (TopCat.toSSetObjEquiv ((C X k).internalNerve.obj K) K).injective
  refine ContinuousMap.ext fun w => ?_
  exact edge_const X k _ j h ((TopCat.toSSetObjEquiv (TopCat.of (M X k)) K s) w)

private abbrev step := selfEqRankMonoidBarTensor X k

private theorem edgeChart_step (f : M X k) :
    (step X k).levelMap 1 (edgeChart X k f) = edgeChart X (k+1) (selfEqTensorOneHom X k f) := by
  apply ((action X (k+1)).levelHomeomorph 1).injective
  refine Eq.trans ?_ (((action X (k+1)).levelHomeomorph 1).apply_symm_apply
    (PUnit.unit, fun _ : Fin 1 => selfEqTensorOneHom X k f)).symm
  refine Prod.ext rfl (funext fun i => ?_)
  have h := (action X k).toLevel_map'_succ (PUnit.unit, fun _ : Fin 1 => f) i
  exact congrArg (fun v : StableAdams.SectionedFibrationClassification.KSpace (PUnit.{2} × M X k) => selfEqTensorOneHom X k v.2) h

def selfEqRankMonoidSingStep : TopCat.toSSet.obj (TopCat.of (M X k)) ⟶
    TopCat.toSSet.obj (TopCat.of (M X (k+1))) :=
  TopCat.toSSet.map (TopCat.ofHom (selfEqTensorOneHom X k).toContinuousMap)

theorem selfEqRankMonoidBarEdgeFamily_stabilize :
    selfEqRankMonoidBarEdgeFamily X k ≫ (step X k).singNerveMap =
      (selfEqRankMonoidSingStep X k ▷ Δ[1]) ≫ selfEqRankMonoidBarEdgeFamily X (k+1) := by
  ext K s
  apply (TopCat.toSSetObjEquiv ((C X (k+1)).internalNerve.obj K) K).injective
  refine ContinuousMap.ext fun w => ?_
  let f := (TopCat.toSSetObjEquiv (TopCat.of (M X k)) K s.1) w
  exact congrArg ((C X (k+1)).levelMap (SSet.stdSimplex.objEquiv s.2)) (edgeChart_step X k f)

theorem selfEqRankMonoidBarEdgeFamily_unit (K : SimplexCategoryᵒᵖ) (α : (Δ[1] : SSet.{1}).obj K) :
    (selfEqRankMonoidBarEdgeFamily X k).app K
      ((TopCat.toSSetObjEquiv (TopCat.of (M X k)) K).symm (ContinuousMap.const _ 1), α) =
        (C X k).singBase PUnit.unit K := by
  have e : edgeChart X k 1 = (C X k).constString PUnit.unit 1 := by
    apply ((action X k).levelHomeomorph 1).injective
    exact ((action X k).levelHomeomorph 1).apply_symm_apply (PUnit.unit, fun _ : Fin 1 => 1)
  apply (TopCat.toSSetObjEquiv ((C X k).internalNerve.obj K) K).injective
  refine ContinuousMap.ext fun w => ?_
  refine (congrArg ((C X k).levelMap (SSet.stdSimplex.objEquiv α)) e).trans ?_
  rfl

end StableAdams.EvenPicardSpectrum
