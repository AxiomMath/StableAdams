module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Filtered.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Finite simplicial sets and based maps

Finite simplicial sets are compact for filtered colimits: their corepresentable functors preserve
filtered colimits (`coyoneda_finite_preservesColimitsOfShape_filtered`). Based maps `A ⟶ K` of
pointed simplicial sets are the vertices of `M(A, K)` (`PtSSet.basedMapEquiv`), compatibly with
postcomposition (`PtSSet.basedMapEquiv_comp`).
-/

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

/-- Finite simplicial sets are compact for filtered colimits. -/
instance coyoneda_finite_preservesColimitsOfShape_filtered (J : Type) [SmallCategory J]
    [IsFiltered J] (X : SSet.{u}) [X.Finite] :
    PreservesColimitsOfShape J (coyoneda.obj (op X)) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (coyoneda.obj (op X)) :=
    preservesFilteredColimitsOfSize_shrink _
  infer_instance

namespace PtSSet

open StableAdams.GammaSpaceHomotopyTheory.PtSSet

lemma hom_zero_ext {n : SimplexCategory} (f g : n ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))

/-- Based maps `A ⟶ K` are the vertices of `M(A, K)`. -/
def basedMapEquiv (A K : PtSSet.{u}) : (A ⟶ K) ≃ MapFam A K ⦋0⦌ where
  toFun φ :=
    { app := fun k _ => φ.app k
      nat := fun θ _ a => app_naturality_toFun φ θ a }
  invFun x :=
    { app := fun k => x.app k (SimplexCategory.const k.unop ⦋0⦌ 0)
      naturality := fun k l θ => by
        apply Pointed.Hom.ext
        funext a
        have h := x.nat θ (SimplexCategory.const k.unop ⦋0⦌ 0) a
        rw [hom_zero_ext (θ.unop ≫ _) (SimplexCategory.const l.unop ⦋0⦌ 0)] at h
        exact h }
  left_inv φ := rfl
  right_inv x := by
    apply MapFam.ext
    funext k α
    rw [hom_zero_ext α (SimplexCategory.const k.unop ⦋0⦌ 0)]

lemma basedMapEquiv_comp {A K K' : PtSSet.{u}} (φ : A ⟶ K) (h : K ⟶ K') :
    basedMapEquiv A K' (φ ≫ h) = ((mapObjMap h).app (op ⦋0⦌)).toFun (basedMapEquiv A K φ) := rfl

variable {J : Type} [SmallCategory J] [IsFiltered J] (A : PtSSet.{u}) [(toSSet.obj A).Finite]
  {F : J ⥤ PtSSet.{u}} {c : Cocone F} (hc : IsColimit c)

include hc

end PtSSet

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
