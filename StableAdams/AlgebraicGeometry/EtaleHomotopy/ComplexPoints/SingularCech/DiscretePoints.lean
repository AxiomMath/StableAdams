module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.ConstantDiagram
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Point maps of a simplicial rigid cover

For an actual simplicial rigid cover `S` of `Xo ⋙ forget`:

* `totPt S m`: the point map `P(U_m) ⟶ P(X_m)` of the degree-`m` total cover;
* `baseCols`: the bisimplicial set with constant columns `P(X_m)`;
* `EtGamma.oneDiagOf C K`: the constant diagram on `K` over the one-object index `OnePt`, followed
  by the coefficient functor `C`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial HomotopicalAlgebra

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace SimplicialRigidCover

open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable {Ω : Type} [Field Ω] {Xo : SimplicialObject (Over SpecC)}
  (S : SimplicialRigidCover Ω (Xo ⋙ Over.forget SpecC))

/-- The point map of the degree-`m` total cover. -/
noncomputable abbrev totPt (m : SimplexCategoryᵒᵖ) :
    Pt ((S.cover m.unop).totalMap ≫ (Xo.obj m).hom) → Pt (Xo.obj m).hom :=
  Pt.map _ (S.cover m.unop).totalMap rfl

/-- The constant columns `P(X_m)`. -/
noncomputable abbrev baseCols : BisSet.{0} := ptDiscFunctor.obj Xo ⋙ Functor.const _

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (Ω Xo)

open StableAdams.EtaleHomotopyType HoLim

variable (C : SSet.{0} ⥤ SSet.{0})

end SimplicialRigidCover

namespace EtGamma

open StableAdams.EtaleHomotopyType HoLim StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover

variable {Ω : Type} [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- The constant one-object diagram on `C K`. -/
noncomputable abbrev oneDiagOf (K : SSet.{0}) : OnePt ⥤ SSet.{0} := (Functor.const OnePt).obj K ⋙ C

variable (X : SimplicialObject Scheme.{0}) [∀ n, IsLocallyNoetherian (X.obj (op n))]

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
