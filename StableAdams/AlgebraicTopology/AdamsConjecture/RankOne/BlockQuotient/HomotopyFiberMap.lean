module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.StructuralMapLift
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ReplacedProjection
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic

@[expose] public section

/-! Anchored degree on the actual structural homotopy fibre. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u

namespace StableAdams.RankOneFiberDegree
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open private endomorphism_eq_nsmul_of_mono from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureFiberDegree

variable {A : RigSObj.{u}} (f : A ⟶ A) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin n)

local notation "Y" => (RF.obj A).X
local notation "Q" => realizedBlockProjection Y d J i
local notation "P" => realizedStructuralTargetProjection Y d J i
local notation "a" => realizedBlockStructural Y d J i
local notation "c" => realizedStructuralBase Y d J
local notation "f₁" => realizedSectionMap (RF.map f) m J (zeroRS m)
local notation "B₀" => SSet.toTop.obj (((RF.obj A).X.sec m J).obj (zeroRS m))

private abbrev blockHom := (show RigSHom Y Y from RF.map f)

/-- Apply the actual block Adams map, then append the supplied return path
in the mapping-path fibre. -/
def replacedBlockReturnedHomotopyFibreMap (b : B₀) (γ : Path (f₁ b) b) :=
  TopCat.ofHom (homotopyFibreSquareMap (realizedBlockMap Y d J i Y (blockHom f)).hom (f₁).hom
    (congrArg TopCat.Hom.hom (realizedBlockMap_projection Y d J i Y (blockHom f))) b) ≫
    homotopyFibrePathEndpoint Q γ

end StableAdams.RankOneFiberDegree
