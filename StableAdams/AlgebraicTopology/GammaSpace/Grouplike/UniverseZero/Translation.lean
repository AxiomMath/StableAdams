module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.UniverseZero.AssociativeMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left translation in a strict simplicial monoid

For a reduced Barratt–Eccles algebra `C` (`AssociativeRectification`: strict associative unital multiplication
`mul`, the simplicial map `muHom C : U C × U C → U C`), `lT a : x ↦ a · x` is left translation by a
vertex `a` (an evaluation `InvertibleVertexTranslation.evV` of the multiplication).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE
  StableAdams.GammaSpaceHomotopyTheory.PtSSet

variable {C : Tmonad.Algebra}

/-- Left translation `x ↦ a · x`. -/
def lT (a : (U C) _⦋0⦌) : U C ⟶ U C := evV ((β_ (U C) (U C)).hom ≫ muHom C) a

end StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence
