module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.LiftOver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.HypercoverLocalSections
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CechSplitting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Čech terms of a simplicial rigid cover are locally of finite type

For a simplicial complex scheme `X` locally of finite type in every degree and every simplicial
rigid cover `U`, each term of the Čech object `SimplicialRigidCover.cechOver U` is étale over a
term of `X`, hence locally of finite type over `ℂ` (`lft_cechOver`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial TopCat

namespace StableAdams.EtaleHomotopyType

namespace Pi0

open StableAdams.AlgebraicPermutativeCategories LiftOver

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)

include hL in
lemma lft_cechOver (U : SimplicialRigidCover ℂ (Xs X)) (k : SimplexCategoryᵒᵖ) :
    LocallyOfFiniteType ((SimplicialRigidCover.cechOver U).obj k).hom := by
  induction k using Opposite.rec with
  | op k =>
    have h₁ : Etale (U.arrows.obj (op k)).hom :=
      (inferInstance : Etale (U.cover k).totalMap)
    have h₂ := CechSplitting.etale_base (U.arrows.obj (op k)) k.len
    have h₃ : LocallyOfFiniteType (show (U.arrows.obj (op k)).right ⟶ SpecC from (X.obj (op k)).hom) :=
      hL k.len
    change LocallyOfFiniteType (CechFace.base (U.arrows.obj (op k)) k.len ≫
      (show (U.arrows.obj (op k)).right ⟶ SpecC from (X.obj (op k)).hom))
    infer_instance

end Pi0

end StableAdams.EtaleHomotopyType
