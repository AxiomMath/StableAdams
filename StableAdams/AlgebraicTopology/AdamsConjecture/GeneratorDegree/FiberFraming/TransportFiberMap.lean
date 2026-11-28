module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.Lift
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.Transport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

private theorem fibreCast_val {E B : TopCat.{u}} (p : E ⟶ B) {v w : B}
    (h : v = w) (z : fiberTop p v) : ((eqToHom (congrArg (fiberTop p) h)) z).val = z.val := by
  cases h
  rfl

variable {A B : RigSObj.{u}} (f : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n)

local notation "P" => realizedProjection (RF.obj B) n J S
local notation "base" K => SSet.toTop.obj (((RF.obj K).X.sec n J).obj (zeroRS n))

def replacedFibreMapAlongTransport
    (x : base A) (y : base B) (β : C(I, base B))
    (T : C(fiberTop P (β 0) × I, SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)))
    (hT : ∀ z, P (T z) = β z.2)
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x)
    (hy : β 1 = y) :
    fiberTop (realizedProjection (RF.obj A) n J S) x ⟶ fiberTop P y :=
  replacedFibreMap f n J S x ≫ eqToHom (congrArg (fiberTop P) hx.symm) ≫
    transportEndpoint P β T hT ≫ eqToHom (congrArg (fiberTop P) hy)

/-- The chosen transport family evaluated after the literal initial Adams map. -/
def replacedTransportLift (x : base A) (β : C(I, base B))
    (T : C(fiberTop P (β 0) × I, SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)))
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x) :
    C(fiberTop (realizedProjection (RF.obj A) n J S) x × I,
      SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)) := by
  let g : fiberTop (realizedProjection (RF.obj A) n J S) x ⟶ fiberTop P (β 0) :=
    replacedFibreMap f n J S x ≫ eqToHom (congrArg (fiberTop P) hx.symm)
  exact T.comp (g.hom.prodMap (ContinuousMap.id I))

theorem replacedTransportLift_over (x : base A) (β : C(I, base B))
    (T : C(fiberTop P (β 0) × I, SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)))
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x)
    (hT : ∀ z, P (T z) = β z.2)
    (z : fiberTop (realizedProjection (RF.obj A) n J S) x × I) :
    P (replacedTransportLift f n J S x β T hx z) = β z.2 :=
  hT _

theorem replacedTransportLift_zero (x : base A) (β : C(I, base B))
    (T : C(fiberTop P (β 0) × I, SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)))
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x)
    (h₀ : ∀ z, T (z, 0) = z.val)
    (z : fiberTop (realizedProjection (RF.obj A) n J S) x) :
    replacedTransportLift f n J S x β T hx (z, 0) = (replacedFibreMap f n J S x z).val :=
  (h₀ _).trans (fibreCast_val P hx.symm _)

/-- The map used for the literal frame label is the actual strict endpoint
of its specified transport, with exactly the same initial map and path. -/
theorem replacedFibreMapAlongTransport_eq_fibreLiftEndpoint (x : base A) (β : C(I, base B))
    (T : C(fiberTop P (β 0) × I, SSet.toTop.obj (((RF.obj B).X.sec n J).obj S)))
    (hx : β 0 = realizedSectionMap (RF.map f) n J (zeroRS n) x) (y : base B)
    (hT : ∀ z, P (T z) = β z.2) (hy : β 1 = y) :
    replacedFibreMapAlongTransport f n J S x y β T hT hx hy =
      fibreLiftEndpoint P (⟨β, hx, hy⟩ : Path _ _)
        (replacedTransportLift f n J S x β T hx)
        (replacedTransportLift_over f n J S x β T hx hT) := by
  apply ConcreteCategory.hom_ext
  intro z
  apply Subtype.ext
  exact fibreCast_val P hy _

end StableAdams.RankOneFiberDegree
