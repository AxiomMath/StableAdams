module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.FilteredFactorization
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.SequentialColimit
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

@[expose] public section
open CategoryTheory Limits Opposite Simplicial MonoidalCategory
universe u v w
namespace StableAdams.GammaSpaceHomotopyTheory.PointedFiniteFiltered
open StableAdams.GammaSpaceHomotopyTheory.PtSSet
variable (J : Type u) [SmallCategory J] [IsFiltered J]

attribute [local instance] IsFiltered.isConnected

instance forgetPt_preservesColimitsOfShape_filtered : PreservesColimitsOfShape J forgetPt.{u} :=
  preservesColimitsOfShape_of_natIso forgetPtIso.symm

instance forgetPt_reflectsColimitsOfShape_filtered : ReflectsColimitsOfShape J forgetPt.{u} :=
  reflectsColimitsOfShape_of_natIso forgetPtIso.symm

instance toSSet_preservesColimitsOfShape_filtered : PreservesColimitsOfShape J toSSet.{u} := by
  apply preservesColimitsOfShape_of_evaluation
  intro k
  exact preservesColimitsOfShape_of_natIso (toSSetEvaluationIso k).symm

variable (A : PtSSet.{u}) [(toSSet.obj A).Finite]

instance coyoneda_simpProd_preservesColimitsOfShape_filtered (m : SimplexCategory) :
    PreservesColimitsOfShape J (coyoneda.obj (op (simpProd A m))) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op (simpProd A m))) :=
    inferInstance
  infer_instance

variable {J} {F : J ⥤ PtSSet.{u}} {c : Cocone F}

/-- Degree `k` of `M(A, -)` applied to a filtered colimit cocone is a colimit of types. -/
noncomputable def isColimitMapCoconeDegree (hc : IsColimit c) (k : SimplexCategoryᵒᵖ) :
    IsColimit (forgetPt.mapCocone
      (((evaluation _ _).obj k).mapCocone ((mapFunctor A).mapCocone c))) := by
  have hc' : IsColimit (toSSet.mapCocone c) := isColimitOfPreserves toSSet hc
  have hP := isColimitOfPreserves (coyoneda.obj (op (simpProd A k.unop))) hc'
  have hdeg := isColimitOfPreserves forgetPt (isColimitOfPreserves ((evaluation _ _).obj k) hc)
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro (x : MapFam A c.pt k.unop)
    obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit hP x.toHom
    change g ≫ toSSet.map (c.ι.app j) = x.toHom at hg
    let y : (F.obj j).obj k :=
      g.app k ((A.obj k).point, SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))
    have hy : ((c.ι.app j).app k).toFun y = (c.pt.obj k).point := by
      have h := congrArg (fun f => f.app k ((A.obj k).point,
        SSet.stdSimplex.objEquiv.symm (𝟙 k.unop))) hg
      exact h.trans (MapFam.basedAt_toHom (m := k.unop) x)
    obtain ⟨j', v, hv⟩ := (Types.FilteredColimit.isColimit_eq_iff' hdeg y
      ((F.obj j).obj k).point).1 (by
        change ((c.ι.app j).app k).toFun y = ((c.ι.app j).app k).toFun ((F.obj j).obj k).point
        rw [hy, (c.ι.app j).app k |>.map_point]; rfl)
    change ((F.map v).app k).toFun y = ((F.map v).app k).toFun ((F.obj j).obj k).point at hv
    have hg' : BasedAt (m := k.unop) (g ≫ toSSet.map (F.map v)) := by
      change ((F.map v).app k).toFun y = _
      rw [hv]
      exact ((F.map v).app k).map_point
    refine ⟨j', MapFam.ofHom _ hg', MapFam.toHom_injective ?_⟩
    refine Eq.trans ?_ (MapFam.toHom_mapObjMap (c.ι.app j') _).symm
    rw [MapFam.toHom_ofHom, ← hg, Category.assoc, ← Functor.map_comp, c.w v]
  · intro i (x : MapFam A (F.obj i) k.unop) (y : MapFam A (F.obj i) k.unop) hxy
    change ((mapObjMap (c.ι.app i)).app k).toFun x = ((mapObjMap (c.ι.app i)).app k).toFun y at hxy
    have h := congrArg MapFam.toHom hxy
    rw [MapFam.toHom_mapObjMap, MapFam.toHom_mapObjMap] at h
    obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hP x.toHom y.toHom).1 h
    refine ⟨j, f, MapFam.toHom_injective ?_⟩
    change x.toHom ≫ toSSet.map (F.map f) = y.toHom ≫ toSSet.map (F.map f) at hf
    exact (MapFam.toHom_mapObjMap _ x).trans (hf.trans (MapFam.toHom_mapObjMap _ y).symm)

/-- `M(A, -)` sends a filtered colimit cocone to a colimit cocone. -/
noncomputable def isColimitMapCocone (hc : IsColimit c) :
    IsColimit ((mapFunctor A).mapCocone c) :=
  evaluationJointlyReflectsColimits _ fun k =>
    isColimitOfReflects forgetPt (isColimitMapCoconeDegree A hc k)

variable (J)

instance mapFunctor_preservesColimitsOfShape_filtered :
    PreservesColimitsOfShape J (mapFunctor A) where
  preservesColimit :=
    ⟨fun hc => ⟨isColimitMapCocone A hc⟩⟩

variable {J}

variable (J : Type u) [SmallCategory J] [IsFiltered J]
variable (A : PtSSet.{u}) [(toSSet.obj A).Finite]

def basedCoyonedaIso : coyoneda.obj (op A) ≅
    mapFunctor A ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ forgetPt :=
  NatIso.ofComponents (fun K => (PuncturedCellRetraction.PtSSet.basedMapEquiv A K).toIso)
    (fun f => by ext g; rfl)

instance based_coyoneda_preserves :
    PreservesColimitsOfShape J (coyoneda.obj (op A)) :=
  preservesColimitsOfShape_of_natIso (basedCoyonedaIso A).symm

variable {J A}

end StableAdams.GammaSpaceHomotopyTheory.PointedFiniteFiltered
