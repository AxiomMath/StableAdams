module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.FramedFamilyLeftImage
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.ZigzagRectification
public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.CoefficientGroups
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.HomotopyGroupInjective
public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.LineClass

@[expose] public section

/-!
# The standard topological simplices are preconnected and nonempty

Instances: for every `n`, the space `stdSimplex ℝ (Fin (n + 1))` is preconnected and nonempty.
-/

noncomputable section

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ArithmeticFractureSquare.ClassicalAdams StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct

variable (βp : C(Grass 1 2 × Tel, Tel))
  (hβf : ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)),
    kzeroTelEquivS.symm (⟦βp.comp ((ContinuousMap.id (Grass 1 2)).prodMap F)⟧ : TCls (Grass 1 2 × X)) =
      bottExt (kzeroTelEquivS.symm (⟦F⟧ : TCls X)))

instance (n : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected

instance (n : ℕ) : Nonempty (stdSimplex ℝ (Fin (n + 1))) := ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.BottAct
