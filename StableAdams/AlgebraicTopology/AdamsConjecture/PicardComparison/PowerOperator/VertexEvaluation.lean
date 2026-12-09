module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Restriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Basic
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.ZeroSphere
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private def simplexVertexParam {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (U : SimplexCategoryᵒᵖ) :
    (plus.obj (Δ[n] : SSet.{0})).obj U :=
  some ((SSet.stdSimplex.{0}.map v).app U (v0 U))

theorem cotensorAtVertex_read {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (A : PtSSet.{0})
    (U : SimplexCategoryᵒᵖ) (F : (ptCotensor (Δ[n] : SSet.{0}) A).obj U) :
    ((cotensorAtVertex v A).app U).toFun F =
      (evalAt U (simplexVertexParam v U)).toFun F := rfl

private theorem cotensorAtVertex_unit {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    cotensorAtVertex v ptS0 = (unitCotensorIso n).hom := by
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext F
  change (F.app U (𝟙 _)).toFun (simplexVertexParam v U) =
    unitFamilyValue F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋n⦌ 0)
  have h := (unitFamilyValue_constant F (𝟙 U.unop) (SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.{0}.map v).app U (v0 U)))).trans
    (unitFamilyValue_constant F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋n⦌ 0)).symm
  simpa only [unitFamilyValue, simplexVertexParam, Equiv.symm_apply_apply] using h

theorem nativeCotensorAtVertex_weak (Y : PtSSet.{0}) (k : ℕ) {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    SSetW.IsWeakEquivalence (toSSet.map (cotensorAtVertex v (maySingularPower Y k))) := by
  cases k with
  | zero =>
    change SSetW.IsWeakEquivalence (toSSet.map (cotensorAtVertex v ptS0))
    rw [cotensorAtVertex_unit]
    exact SSetW.isWeakEquivalence_of_isIso _
  | succ k =>
    change SSetW.IsWeakEquivalence (toSSet.map (cotensorAtVertex v (PtTop.sing (mayRealPower Y (k + 1)))))
    let : SSet.KanComplex (toSSet.obj (PtTop.sing (mayRealPower Y (k + 1)))) :=
      singularComplex_kanComplex _
    exact cotensorAtVertex_weak v _

def orderedCotensorAtVertex {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    (xs : List PtSSet.{0}) → orderedTensor (xs.map (ptCotensor (Δ[n] : SSet.{0}))) ⟶
      orderedTensor xs :=
  List.rec (motive := fun xs ↦ orderedTensor (xs.map (ptCotensor (Δ[n] : SSet.{0}))) ⟶
    orderedTensor xs) (𝟙 _) (fun A _ f ↦ smashMap (cotensorAtVertex v A) f)

theorem smashMap_weak {A B A' B' : PtSSet.{0}} {f : A ⟶ A'} {g : B ⟶ B'}
    (hf : SSetW.IsWeakEquivalence (toSSet.map f)) (hg : SSetW.IsWeakEquivalence (toSSet.map g)) :
    SSetW.IsWeakEquivalence (toSSet.map (smashMap f g)) := by
  have h : smashMap f g = smashMap f (𝟙 B) ≫ smashMap (𝟙 A') g :=
    NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)
  rw [h, toSSet.map_comp]
  exact (StableAdams.SectionedFibrationClassification.Bilinear.smashMap_left_weak f B hf).comp
    (StableAdams.SectionedFibrationClassification.Bilinear.smashMap_right_weak A' g hg)

theorem orderedNativeAtVertex_weak (Y : PtSSet.{0}) (is : List ℕ) {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) :
    SSetW.IsWeakEquivalence (toSSet.map (orderedCotensorAtVertex v (is.map (maySingularPower Y)))) := by
  induction is with
  | nil => exact SSetW.isWeakEquivalence_of_isIso (toSSet.map (𝟙 _))
  | cons i is ih => exact smashMap_weak (nativeCotensorAtVertex_weak Y i v) ih

private theorem orderedCotensorAtVertex_read {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌)
    (xs : List PtSSet.{0}) (U : SimplexCategoryᵒᵖ)
    (z : (orderedTensor (xs.map (ptCotensor (Δ[n] : SSet.{0})))).obj U) :
    ((orderedCotensorAtVertex v xs).app U).toFun z =
      (evalOrdered U (simplexVertexParam v U) xs).toFun z := by
  induction xs with
  | nil => rfl
  | cons A xs ih =>
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective z
    change PointedSmash.mk (((cotensorAtVertex v A).app U).toFun a)
        (((orderedCotensorAtVertex v xs).app U).toFun b) =
      PointedSmash.mk ((evalAt U (simplexVertexParam v U)).toFun a)
        ((evalOrdered U (simplexVertexParam v U) xs).toFun b)
    exact congrArg₂ PointedSmash.mk (cotensorAtVertex_read v A U a) (ih b)

private def simplexVertex {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) : simplexParameter n :=
  stdSimplex.map v.toOrderHom default

private theorem simplexVertexParam_map {n : ℕ} (v : ⦋0⦌ ⟶ ⦋n⦌) (U : SimplexCategoryᵒᵖ) :
    simplexVertexParam v U =
      some (SSet.stdSimplex.objEquiv.{0}.symm (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ v)) := by
  unfold simplexVertexParam v0
  rw [SSet.stdSimplex.objEquiv_symm_comp]

variable {X : PtSSet.{1}}
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

private def mayVertexLabelMap {n q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌)
    (g : C(simplexParameter q, SM X (n+1))) : commonRealPointed X n ⟶ commonRealPointed X n :=
  ⟨(commonEvalLabelFamily X g).comp ⟨fun a ↦ (simplexVertex v, a),
    continuous_const.prodMk continuous_id⟩, commonEvalLabelFamily_mark X g (simplexVertex v)⟩

private def nativeFamilyAtVertex {n q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌) (g : C(simplexParameter q, SM X n)) :
    maySingularPower (smallPointed X) n ⟶ maySingularPower (smallPointed X) n := by
  cases n with
  | zero => exact 𝟙 _
  | succ n => exact PtTop.singMap (mayVertexLabelMap v g)

private theorem nativeFamilyAtVertex_weak {n q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌) (g : C(simplexParameter q, SM X n)) :
    SSetW.IsWeakEquivalence (toSSet.map (nativeFamilyAtVertex v g)) := by
  cases n with
  | zero => exact SSetW.isWeakEquivalence_of_isIso (toSSet.map (𝟙 _))
  | succ n =>
    let f := mayVertexLabelMap v g
    let a := g (simplexVertex v)
    obtain ⟨inv, _, hl, hr⟩ := sv_heq a
    let e : ContinuousMap.HomotopyEquiv (RV X (n + 1)) (RV X (n + 1)) :=
      ⟨⟨sv a, continuous_sv a⟩, inv, hl.map (fun h ↦ h.toHomotopy), hr.map (fun h ↦ h.toHomotopy)⟩
    let h := (smallPowerTensorHomeo X n).toHomotopyEquiv
    let ec := h.symm.trans (e.trans h)
    have he : ec.toFun = f.f := ContinuousMap.ext fun _ ↦ rfl
    exact StableAdams.ConnectiveComplexKTheory.isWeakEquivalence_toSSet_map (TopCat.ofHom f.f)
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
        (he ▸ StableAdams.ArithmeticFractureSquare.Serre.isCubicalWeakEquivalence_of_homotopyEquiv ec))

set_option backward.isDefEq.respectTransparency false in
private theorem nativeFamilyAtVertex_read {n q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌)
    (g : C(simplexParameter q, SM X n)) (U : SimplexCategoryᵒᵖ)
    (a : (maySingularPower (smallPointed X) n).obj U) :
    ((maySingularPowerFamily X g).app U).toFun (PointedSmash.mk (simplexVertexParam v U) a) =
      ((nativeFamilyAtVertex v g).app U).toFun a := by
  cases n with
  | zero => rfl
  | succ n =>
    let A := commonRealPointed X n
    apply (A.X.toSSetObjEquiv U).injective
    apply ContinuousMap.ext
    intro z
    rw [simplexVertexParam_map]
    change A.X.toSSetObjEquiv U (((singularEvalLabel X g).app U).toFun
      (PointedSmash.mk (some (SSet.stdSimplex.objEquiv.{0}.symm
        (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ v))) a)) z = _
    refine (singularEvalLabel_read X g U (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ v) a z).trans ?_
    have ht : stdSimplex.map (SimplexCategory.const U.unop ⦋0⦌ 0 ≫ v).toOrderHom
        (simplexParameterHomeo _ z) = simplexVertex v := by
      change stdSimplex.map (v.toOrderHom ∘ (SimplexCategory.const U.unop ⦋0⦌ 0).toOrderHom)
        (simplexParameterHomeo _ z) = _
      exact (stdSimplex.map_comp_apply (SimplexCategory.const U.unop ⦋0⦌ 0).toOrderHom
        v.toOrderHom (simplexParameterHomeo _ z)).symm.trans
        (congrArg (stdSimplex.map v.toOrderHom) (Subsingleton.elim _ _))
    rw [ht]
    rfl

theorem nativeOrderedAction_vertex {q : ℕ} (is : List ℕ)
    (g : C(simplexParameter q, SM X is.sum)) (v : ⦋0⦌ ⟶ ⦋q⦌) :
    orderedAction (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) is) ≫ maySingularPowerFamily X g) ≫
        cotensorAtVertex v (maySingularPower (smallPointed X) is.sum) =
      orderedCotensorAtVertex v (is.map (maySingularPower (smallPointed X))) ≫
        maySingularPowerFold (smallPointed X) is ≫ nativeFamilyAtVertex v g := by
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext z
  let xs := is.map (maySingularPower (smallPointed X))
  let F := smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) is) ≫ maySingularPowerFamily X g
  change ((cotensorAtVertex v _).app U).toFun (((orderedAction F).app U).toFun z) = _
  rw [cotensorAtVertex_read]
  change ((((orderedAction F).app U).toFun z).app U (𝟙 _)).toFun (simplexVertexParam v U) = _
  rw [orderedAction_apply]
  change ((maySingularPowerFamily X g).app U).toFun (PointedSmash.mk (simplexVertexParam v U)
      (((maySingularPowerFold (smallPointed X) is).app U).toFun
        ((evalOrdered U (simplexVertexParam v U) xs).toFun z))) =
    ((nativeFamilyAtVertex v g).app U).toFun
      (((maySingularPowerFold (smallPointed X) is).app U).toFun
        (((orderedCotensorAtVertex v xs).app U).toFun z))
  rw [nativeFamilyAtVertex_read, orderedCotensorAtVertex_read]

theorem nativeOrderedAction_weak_of_fold {q : ℕ} (is : List ℕ)
    (g : C(simplexParameter q, SM X is.sum))
    (hf : SSetW.IsWeakEquivalence (toSSet.map (maySingularPowerFold (smallPointed X) is))) :
    SSetW.IsWeakEquivalence (toSSet.map
      (orderedAction (smashMap (𝟙 _) (maySingularPowerFold (smallPointed X) is) ≫ maySingularPowerFamily X g))) := by
  let v : ⦋0⦌ ⟶ ⦋q⦌ := SimplexCategory.const ⦋0⦌ ⦋q⦌ 0
  apply SSetW.IsWeakEquivalence.of_comp_left (nativeCotensorAtVertex_weak (smallPointed X) is.sum v)
  rw [← toSSet.map_comp, nativeOrderedAction_vertex, toSSet.map_comp, toSSet.map_comp]
  exact (orderedNativeAtVertex_weak (smallPointed X) is v).comp
    (hf.comp (nativeFamilyAtVertex_weak v g))

end StableAdams.EvenPicardSpectrum.MayRectification
