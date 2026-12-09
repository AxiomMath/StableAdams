module

public import StableAdams.Topology.Homotopy.MappingPathSpace.BasedPathFibration
public import StableAdams.AlgebraicTopology.RationalHomotopy.OddSphere.EilenbergMacLaneModel
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open StableAdams.ArithmeticFractureSquare
open scoped Topology.Homotopy
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

def loopsPathHomeomorph {X : Type} [TopologicalSpace X] (x : X) :
    EMPathFibration.Loops x ≃ₜ Path x x where
  toFun γ := ⟨γ.1.1, γ.1.2, γ.2⟩
  invFun γ := ⟨⟨γ.toContinuousMap, γ.source⟩, γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_rng.2
    (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun := (continuous_induced_dom.subtype_mk _).subtype_mk _

theorem loopsPathHomeomorph_base {X : Type} [TopologicalSpace X] (x : X) :
    loopsPathHomeomorph x (EMPathFibration.loopBase x) = Path.refl x := rfl

theorem pathLoop_hasPointedCWType {X : Type} [TopologicalSpace X] (x : X)
    (hX : NDR.IsClosedHEP.{0} ({x} : Set X)) (hCW : CWHEP.HasCWType X) :
    Telescope.HasPointedCWType (Path x x) (Path.refl x) :=
  PostnikovFibers.hasPointedCWType_of_homeomorph
    (EMPathFibration.hasPointedCWType_loops hX hCW)
    (loopsPathHomeomorph x) (loopsPathHomeomorph_base x)

theorem sphereLoop_hasPointedCWType (n : ℕ) (x : StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n) :
    Telescope.HasPointedCWType (Path x x) (Path.refl x) :=
  pathLoop_hasPointedCWType x (CWCat.isClosedHEP_singleton_univ x)
    (PostnikovTower.hasCWType_of_cwComplex_univ (StableAdams.SphereKTheory.EuclideanUnitSphere.Sphere n))

theorem nativeLoop_hasPointedCWType (n : ℕ) (x : EM.SpherePostnikovSection n) :
    Telescope.HasPointedCWType (Path x x) (Path.refl x) :=
  pathLoop_hasPointedCWType x (EM.SpherePostnikovSection.isClosedHEP_base n x)
    (PostnikovTower.hasCWType_of_cwComplex_univ (EM.SpherePostnikovSection n))

end StableAdams.OddSphereHomotopyType.Rational
