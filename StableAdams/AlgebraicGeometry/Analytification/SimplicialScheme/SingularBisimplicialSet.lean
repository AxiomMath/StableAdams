module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import Mathlib.AlgebraicTopology.SingularSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic point spaces of simplicial complex schemes and constant singular simplices
-/

open CategoryTheory AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

/-- The analytic point-space functor on complex schemes `X ⟶ Spec ℂ`. -/
noncomputable def ptFunctor : Over SpecC ⥤ TopCat.{0} where
  obj X := TopCat.of (Pt X.hom)
  map {X Y} f := TopCat.ofHom ⟨Pt.map X.hom f.left (Over.w f), continuous_Pt_map _ _ _ _⟩
  map_id X := by
    ext x
    exact Category.comp_id _
  map_comp f g := by
    ext x
    exact (Category.assoc _ _ _).symm

/-- The original (discrete) point simplicial set `P(X_•)`. -/
noncomputable def ptDiscFunctor : SimplicialObject (Over SpecC) ⥤ SSet.{0} :=
  (Functor.whiskeringRight _ _ _).obj (ptFunctor ⋙ forget TopCat)

/-- The singular bisimplicial set `B_{m,n} = Sing_m (P(X_n))`. -/
noncomputable def singBisimp : SimplicialObject (Over SpecC) ⥤
    (SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ Type) :=
  (Functor.whiskeringRight _ _ _).obj (ptFunctor ⋙ TopCat.toSSet)

/-- The constant singular simplex at a point. -/
noncomputable def constSimplex {Y : TopCat.{0}} (n : SimplexCategoryᵒᵖ) (y : Y) :
    (TopCat.toSSet.obj Y).obj n :=
  ULift.up (TopCat.ofHom (ContinuousMap.const _ y))

/-- The natural simplicial map
`P(X_•)_disc ⟶ diag B`, `x ∈ P(X_n) ↦ (Δ^n_top → P(X_n))` constant at `x`. -/
noncomputable def constSingular : ptDiscFunctor ⟶ singBisimp ⋙ bisimplicialDiag where
  app X :=
    { app := fun n => TypeCat.ofHom fun x => constSimplex n x
      naturality := fun n m α => by
        ext x
        rfl }
  naturality X Y f := by
    ext n x
    rfl

end StableAdams.AlgebraicPermutativeCategories
