module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.DiagonalBasepoint
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical rigid lift of a geometric point

For a geometric point `x₀ : Spec Ω ⟶ X_0` of a simplicial scheme and a simplicial rigid
hypercovering `S`, the geometric point `gP x₀ S` of `U_{0,0}` lies over `x₀` (`gP_aug`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace OrdSimpHypercover

open FatSimplicial SimplicialRigidHypercover

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)]
  (hΩ : ∀ (n : SimplexCategoryᵒᵖ) (z : X.obj n),
    Nonempty ((X.obj n).residueField z ⟶ CommRingCat.of Ω))
  (x₀ : Spec (.of Ω) ⟶ X.obj (op ⦋0⦌))

omit [∀ n, IsLocallyNoetherian (X.obj n)] in
lemma gP_aug (S : SimplicialRigidHypercover Ω X) :
    gP x₀ S ≫ ((S.hc ⦋0⦌).W.obj (op ⦋0⦌)).hom = x₀ := by
  simp only [gP, Category.assoc]
  rw [← (S.hc ⦋0⦌).w₀, Iso.inv_hom_id_assoc]
  have h1 : ∀ A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op ⦋0⦌)),
      (A.nbhd x₀).u ≫ Sigma.ι (fun y => (A.nbhd y).U) x₀ ≫ A.totalMap = x₀ := fun A => by
    rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]
  exact h1 _

end OrdSimpHypercover

end StableAdams.EtaleHomotopyType
