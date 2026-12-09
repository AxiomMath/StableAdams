module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.BaseSliceNormalization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed singular complexes `Sing ℂP¹` and `Sing T`

* `ptSing X x₀`: the singular complex of a space, pointed at the degenerate simplices at `x₀`;
* `SP1 := ptSing ℂP¹ P0` and `STp := ptSing T tb`.
-/

noncomputable section

open CategoryTheory Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The singular complex of a space, pointed at the degenerate simplices at `x₀`. -/
def ptSing (X : TopCat.{0}) (x0 : X) : PtSSet.{0} where
  obj K := ⟨(TopCat.toSSet.obj X).obj K, (X.toSSetObjEquiv K).symm (ContinuousMap.const _ x0)⟩
  map θ := ⟨fun s => (TopCat.toSSet.obj X).map θ s, rfl⟩
  map_id K := Pointed.Hom.ext (funext fun s => ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_id K) s)
  map_comp f g := Pointed.Hom.ext (funext fun s =>
    ConcreteCategory.congr_hom ((TopCat.toSSet.obj X).map_comp f g) s)

/-- `Sing ℂP¹`, pointed at `P₀`. -/
abbrev SP1 : PtSSet.{0} := ptSing (TopCat.of (Grass 1 2)) P0

/-- `Sing T`, pointed at `tb`. -/
abbrev STp : PtSSet.{0} := ptSing (TopCat.of Tel) tb

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
