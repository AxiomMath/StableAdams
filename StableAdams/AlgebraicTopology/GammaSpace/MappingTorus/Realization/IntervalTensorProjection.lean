module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Realization.IntervalTensor
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.RealizationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative realization of a Γ tensor square

An actual square with four prescribed sides realizes to a jointly continuous
homotopy of interval maps, relative to both ends and the whole torus vertex space.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.SectionedFibrationClassification.BFGamma StableAdams.SequentialMappingCone.SequentialCone StableAdams.MappingTorusLoopClass
open scoped unitInterval Topology.Homotopy
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
open ClosedMappingTorus

/-- The Γ tensor projection forgets the entire continuous interval parameter. -/
theorem gammaIntervalReal_projection (B : GammaSpace.{u}) (t : unitInterval)
    (x : |toSSet.obj (B.nabla.E 0)|) :
    realizedSpectrumMap (GammaSpace.nablaMap (tensEps B interval))
      (gammaIntervalReal B (t, x)) = x := by
  have h : gammaIntervalSimplex B ≫
      toSSet.map ((GammaSpace.nablaMap (tensEps B interval)).f 0) =
        CartesianMonoidalCategory.fst (toSSet.obj (B.nabla.E 0)) interval := by
    apply NatTrans.ext
    funext k
    exact ConcreteCategory.hom_ext _ _ fun _ => rfl
  change SSet.toTop.map (toSSet.map ((GammaSpace.nablaMap (tensEps B interval)).f 0))
    (SSet.toTop.map (gammaIntervalSimplex B) _) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, h]
  have hc := congrArg Prod.fst ((coordEquiv (toSSet.obj (B.nabla.E 0)) interval).apply_symm_apply
    (x, intervalHomeo t))
  rw [coordEquiv_apply] at hc
  exact hc

/-- A constant Γ interval map realizes to the actual base map at every parameter. -/
theorem gammaIntervalEval_constant {B C : GammaSpace.{u}} (j : B ⟶ C)
    (t : unitInterval) (x : |toSSet.obj (B.nabla.E 0)|) :
    gammaIntervalEval (tensEps B interval ≫ j) (t, x) =
      realizedSpectrumMap (GammaSpace.nablaMap j) x := by
  change realizedSpectrumMap (nablaFunctor.map (tensEps B interval ≫ j)) _ = _
  rw [CategoryTheory.Functor.map_comp, realizedSpectrumMap_comp]
  change realizedSpectrumMap (GammaSpace.nablaMap j)
    (realizedSpectrumMap (GammaSpace.nablaMap (tensEps B interval)) _) = _
  rw [gammaIntervalReal_projection]

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C)
  (H₀ H₁ : tensObj B interval ⟶ C)
  (h₀₀ : gammaEndpoint B 0 ≫ H₀ = j) (h₀₁ : gammaEndpoint B 1 ≫ H₀ = f ≫ j)
  (h₁₀ : gammaEndpoint B 0 ≫ H₁ = j) (h₁₁ : gammaEndpoint B 1 ≫ H₁ = f ≫ j)
  (M : tensObj (tensObj B interval) interval ⟶ C)
  (hs₀ : gammaEndpoint (tensObj B interval) 0 ≫ M = H₀)
  (hs₁ : gammaEndpoint (tensObj B interval) 1 ≫ M = H₁)
  (ht₀ : tensMapL (gammaEndpoint B 0) interval ≫ M = tensEps B interval ≫ j)
  (ht₁ : tensMapL (gammaEndpoint B 1) interval ≫ M = tensEps B interval ≫ (f ≫ j))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
