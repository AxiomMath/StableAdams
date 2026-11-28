module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.MappingComplex.SquareSimplexGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherence from actual two-simplices of the Γ mapping complex

Two simplex maps with equal diagonal and the four specified faces construct
an actual square and a jointly continuous relative family of the original tracks.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- On a representable tensor, the actual Γ adjunction is the simplicial Yoneda map. -/
theorem gammaRepresentableAdjunction {B C : GammaSpace.{u}} {n : ℕ}
    (H : tensObj B (Δ[n] : SSet.{u}) ⟶ C) :
    mapEquiv B (Δ[n] : SSet.{u}) C H = SSet.yonedaEquiv.symm H := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro t
  rfl

/-- A pair of actual mapping-complex two-simplices determines the complete simplicial square. -/
def gammaTriangleSquare {B C : GammaSpace.{u}}
    (α β : (mapC B C).obj (op ⦋2⦌))
    (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β) :
    interval ⊗ interval ⟶ mapC B C :=
  squareOfTriangles (SSet.yonedaEquiv.symm α) (SSet.yonedaEquiv.symm β)
    (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hd])

/-- The constructed bottom side is the complete degree-one face of the lower simplex. -/
theorem gammaTriangleSquare_outer_zero {B C : GammaSpace.{u}}
    (α β : (mapC B C).obj (op ⦋2⦌))
    (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β) :
    squareOuterSide 0 ≫ gammaTriangleSquare α β hd =
      mapEquiv B interval C ((mapC B C).δ 2 β) := by
  rw [gammaTriangleSquare, squareOfTriangles_outer_zero,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, gammaRepresentableAdjunction]

/-- The constructed top side is the complete degree-one face of the upper simplex. -/
theorem gammaTriangleSquare_outer_one {B C : GammaSpace.{u}}
    (α β : (mapC B C).obj (op ⦋2⦌))
    (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β) :
    squareOuterSide 1 ≫ gammaTriangleSquare α β hd =
      mapEquiv B interval C ((mapC B C).δ 0 α) := by
  rw [gammaTriangleSquare, squareOfTriangles_outer_one,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, gammaRepresentableAdjunction]

/-- The constructed left side retains the complete upper simplex's initial face. -/
theorem gammaTriangleSquare_inner_zero {B C : GammaSpace.{u}}
    (α β : (mapC B C).obj (op ⦋2⦌))
    (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β) :
    squareInnerSide 0 ≫ gammaTriangleSquare α β hd =
      mapEquiv B interval C ((mapC B C).δ 2 α) := by
  rw [gammaTriangleSquare, squareOfTriangles_inner_zero,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, gammaRepresentableAdjunction]

/-- The constructed right side retains the complete lower simplex's final face. -/
theorem gammaTriangleSquare_inner_one {B C : GammaSpace.{u}}
    (α β : (mapC B C).obj (op ⦋2⦌))
    (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β) :
    squareInnerSide 1 ≫ gammaTriangleSquare α β hd =
      mapEquiv B interval C ((mapC B C).δ 0 β) := by
  rw [gammaTriangleSquare, squareOfTriangles_inner_one,
    SSet.stdSimplex.δ_comp_yonedaEquiv_symm, gammaRepresentableAdjunction]

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (e₀ e₁ : SSet.Edge (X := mapC B C) (gammaMapVertex j) (gammaMapVertex (f ≫ j)))
  (α β : (mapC B C).obj (op ⦋2⦌))
  (hd : (mapC B C).δ (1 : Fin 3) α = (mapC B C).δ 1 β)
  (hs₀ : (mapC B C).δ (2 : Fin 3) β = e₀.edge)
  (hs₁ : (mapC B C).δ (0 : Fin 3) α = e₁.edge)
  (ht₀ : (mapC B C).δ (2 : Fin 3) α = tensEps B interval ≫ j)
  (ht₁ : (mapC B C).δ (0 : Fin 3) β = tensEps B interval ≫ (f ≫ j))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
