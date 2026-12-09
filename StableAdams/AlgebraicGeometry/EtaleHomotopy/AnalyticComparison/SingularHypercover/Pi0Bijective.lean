module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.EtaleHypercovering
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Diagonal terms of a rigid hypercover are locally of finite type

For a simplicial complex scheme `X` locally of finite type in every degree and every pointed rigid
hypercover `V` of `X`, the diagonal terms `V_{k,k}` are étale over `X_k`, hence locally of finite
type over `ℂ` (`lft_diag`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace Pi0

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Generality LiftOver

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)

include hL in
lemma lft_diag (V : (letI := isLocallyNoetherian_of_lft X hL; SimplicialRigidHypercover ℂ (Xs X)))
    (k : SimplexCategoryᵒᵖ) :
    letI := isLocallyNoetherian_of_lft X hL
    LocallyOfFiniteType ((bisimplicialDiag.obj (hypOverF.obj V)).obj k).hom := by
  letI := isLocallyNoetherian_of_lft X hL
  induction k using Opposite.rec with
  | op k =>
    change LocallyOfFiniteType (((V.hc k).W.obj (op k)).hom ≫ (X.obj (op k)).hom)
    have := (V.hc k).etale_obj k.len k.len le_rfl
    have : LocallyOfFiniteType (X.obj (op k)).hom := hL k.len
    infer_instance

end Pi0

end StableAdams.EtaleHomotopyType
