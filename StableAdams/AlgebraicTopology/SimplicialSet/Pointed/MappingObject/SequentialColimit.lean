module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.CircleQuotient
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Pointed mapping objects out of finite sources commute with sequential colimits

For a pointed simplicial set `A` whose underlying simplicial set is finite, the functor
`M(A, -)` preserves colimits of shape `ℕ`: the comparison `colim_j M(A, K_j) → M(A, colim_j K_j)`
is an isomorphism. In particular this holds
for the simplicial circle, so the simplicial loop functor `Ωₛ` commutes with sequential colimits.

An `m`-simplex of `M(A, K)` is the same as a simplicial map `A × Δ[m] → K` sending `* × Δ[m]` to
the basepoint; the finite simplicial set `A × Δ[m]` is finitely presentable, and the basepoint
condition concerns a single simplex.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtSSet

/-! ### Finiteness of the circle -/

instance epi_circleQuot : Epi CircleQuotient.quot.{u} := by
  rw [NatTrans.epi_iff_epi_app]
  intro K
  rw [epi_iff_surjective]
  rintro ⟨j⟩
  refine ⟨CircleQuotient.ofMono (Circle.uncut j), ?_⟩
  change (⟨Circle.act (Circle.uncut j) 1⟩ : ULift _) = ⟨j⟩
  rw [Circle.act_uncut]

instance finite_ptCircle : (toSSet.obj ptCircle.{u}).Finite :=
  SSet.finite_of_epi CircleQuotient.quot

/-! ### Sequential colimits are computed on underlying types -/

attribute [local instance] IsFiltered.isConnected

/-- `forgetPt` agrees with the forgetful functor through `Under PUnit`. -/
def forgetPtIso : forgetPt.{u} ≅ PointedLim.forgetUnder :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

instance forgetPt_preservesColimitsOfShape_nat : PreservesColimitsOfShape ℕ forgetPt.{u} :=
  preservesColimitsOfShape_of_natIso forgetPtIso.symm

instance forgetPt_reflectsColimitsOfShape_nat : ReflectsColimitsOfShape ℕ forgetPt.{u} :=
  reflectsColimitsOfShape_of_natIso forgetPtIso.symm

/-- `toSSet` followed by evaluation is evaluation followed by `forgetPt`. -/
def toSSetEvaluationIso (k : SimplexCategoryᵒᵖ) :
    toSSet.{u} ⋙ (evaluation _ _).obj k ≅ (evaluation _ _).obj k ⋙ forgetPt :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

instance toSSet_preservesColimitsOfShape_nat : PreservesColimitsOfShape ℕ toSSet.{u} := by
  apply preservesColimitsOfShape_of_evaluation
  intro k
  exact preservesColimitsOfShape_of_natIso (toSSetEvaluationIso k).symm

/-! ### Simplices of `M(A, K)` as maps out of `A × Δ[m]` -/

/-- The simplicial set `A × Δ[m]`. -/
abbrev simpProd (A : PtSSet.{u}) (m : SimplexCategory) : SSet.{u} :=
  toSSet.obj A ⊗ SSet.stdSimplex.{u}.obj m

variable {A K : PtSSet.{u}} {m : SimplexCategory}

/-- The map `A × Δ[m] → K`, `(a, α) ↦ φₖ(α)(a)`, of an `m`-simplex `φ` of `M(A, K)`. -/
def MapFam.toHom (φ : MapFam A K m) : simpProd A m ⟶ toSSet.obj K where
  app k := TypeCat.ofHom fun x => (φ.app k (SSet.stdSimplex.objEquiv x.2)).toFun x.1
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact φ.nat θ (SSet.stdSimplex.objEquiv x.2) x.1

lemma MapFam.toHom_app (φ : MapFam A K m) (k : SimplexCategoryᵒᵖ)
    (x : (simpProd A m).obj k) :
    φ.toHom.app k x = (φ.app k (SSet.stdSimplex.objEquiv x.2)).toFun x.1 := rfl

/-- The basepoint condition on a map `A × Δ[m] → K`: it sends `(*, id)` to the basepoint. -/
def BasedAt (f : simpProd A m ⟶ toSSet.obj K) : Prop :=
  f.app (op m) ((A.obj (op m)).point, SSet.stdSimplex.objEquiv.symm (𝟙 m)) = (K.obj (op m)).point

lemma BasedAt.app {f : simpProd A m ⟶ toSSet.obj K} (hf : BasedAt f)
    (k : SimplexCategoryᵒᵖ) (α : k.unop ⟶ m) :
    f.app k ((A.obj k).point, SSet.stdSimplex.objEquiv.symm α) = (K.obj k).point := by
  have h := congrArg (fun g => g ((A.obj (op m)).point, SSet.stdSimplex.objEquiv.symm (𝟙 m)))
    (congrArg ConcreteCategory.hom (f.naturality α.op))
  change f.app k ((A.map α.op).toFun (A.obj (op m)).point,
      (SSet.stdSimplex.{u}.obj m).map α.op (SSet.stdSimplex.objEquiv.symm (𝟙 m))) =
    (K.map α.op).toFun (f.app (op m) _) at h
  rw [(A.map α.op).map_point, SSet.stdSimplex.map_objEquiv_symm, hf, (K.map α.op).map_point] at h
  simpa using h

/-- The `m`-simplex of `M(A, K)` of a based map `A × Δ[m] → K`. -/
def MapFam.ofHom (f : simpProd A m ⟶ toSSet.obj K) (hf : BasedAt f) : MapFam A K m where
  app k α := ⟨fun a => f.app k (a, SSet.stdSimplex.objEquiv.symm α), hf.app k α⟩
  nat θ α a :=
    congrArg (fun g => g (a, SSet.stdSimplex.objEquiv.symm α))
      (congrArg ConcreteCategory.hom (f.naturality θ))

lemma MapFam.toHom_ofHom (f : simpProd A m ⟶ toSSet.obj K) (hf : BasedAt f) :
    (MapFam.ofHom f hf).toHom = f := by
  ext k x
  change f.app k (x.1, SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.2)) = f.app k x
  rw [Equiv.symm_apply_apply]
  rfl

lemma MapFam.toHom_injective : Function.Injective (MapFam.toHom (A := A) (K := K) (m := m)) := by
  intro φ ψ h
  apply MapFam.ext; funext k α
  apply Pointed.Hom.ext; funext a
  have := congrArg (fun g => g.app k (a, SSet.stdSimplex.objEquiv.symm α)) h
  change (φ.app k (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.symm α))).toFun a =
    (ψ.app k (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.symm α))).toFun a at this
  rwa [Equiv.apply_symm_apply] at this

lemma MapFam.basedAt_toHom (φ : MapFam A K m) : BasedAt (m := m) φ.toHom :=
  (φ.app (op m) _).map_point

lemma MapFam.toHom_mapObjMap {K' : PtSSet.{u}} (h : K ⟶ K') (φ : MapFam A K m) :
    (((mapObjMap h).app (op m)).toFun φ).toHom = φ.toHom ≫ toSSet.map h := rfl


/-! ### `M(A, -)` preserves sequential colimits for finite `A` -/

variable (A) [(toSSet.obj A).Finite]

instance coyoneda_simpProd_preservesColimitsOfShape_nat (m : SimplexCategory) :
    PreservesColimitsOfShape ℕ (coyoneda.obj (op (simpProd A m))) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op (simpProd A m))) :=
    preservesFilteredColimitsOfSize_shrink _
  infer_instance

variable {F : ℕ ⥤ PtSSet.{u}} {c : Cocone F}

/-- Degree `k` of `M(A, -)` applied to a sequential colimit cocone is a colimit of types. -/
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


/-- `M(A, -)` sends a sequential colimit cocone to a colimit cocone. -/
noncomputable def isColimitMapCocone (hc : IsColimit c) :
    IsColimit ((mapFunctor A).mapCocone c) :=
  evaluationJointlyReflectsColimits _ fun k =>
    isColimitOfReflects forgetPt (isColimitMapCoconeDegree A hc k)

instance mapFunctor_preservesColimitsOfShape_nat :
    PreservesColimitsOfShape ℕ (mapFunctor A) where
  preservesColimit {F} :=
    preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (isColimitMapCocone A (colimit.isColimit F))

/-- `colim_j M(A, K_j) → M(A, colim_j K_j)` is an isomorphism for finite `A`. -/
theorem isIso_colimit_post_mapFunctor_of_finite (F : ℕ ⥤ PtSSet.{u}) :
    IsIso (colimit.post F (mapFunctor A)) := inferInstance

end PtSSet

/-- The simplicial loop functor `Ωₛ = M(C, -)` preserves sequential colimits. -/
instance PtSSet.loop_preservesColimitsOfShape_nat :
    PreservesColimitsOfShape ℕ (PtSSet.mapFunctor ptCircle.{u}) := inferInstance

/-- `colim_j Ωₛ K_j → Ωₛ (colim_j K_j)` is an isomorphism. -/
theorem isIso_colimit_post_mapFunctor (F : ℕ ⥤ PtSSet.{u}) :
    IsIso (colimit.post F (PtSSet.mapFunctor ptCircle)) :=
  PtSSet.isIso_colimit_post_mapFunctor_of_finite ptCircle F

end StableAdams.GammaSpaceHomotopyTheory
