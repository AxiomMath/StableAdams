module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp
open StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {m : ℕ} (F : RS m ⥤ SSet.{u})

abbrev singularDiagram : RS m ⥤ SSet.{u} := F ⋙ SSet.toTop ⋙ TopCat.toSSet

theorem singular_projection_kan (V : RS m)
    (hkan : SSet.modelCategoryQuillen.J.rlp (projection F V)) :
    SSet.modelCategoryQuillen.J.rlp (projection (singularDiagram F) V) := by
  have : Fibration (projection F V) := (SSet.modelCategoryQuillen.fibration_iff _).2 hkan
  have hh := StableAdams.GammaSpaceHomotopyTheory.Serre.fibration_toSSet_toTop (projection F V)
  exact (SSet.modelCategoryQuillen.fibration_iff _).1 hh

theorem singular_projection_sharp (V : RS m)
    (hkan : SSet.modelCategoryQuillen.J.rlp (projection F V)) :
    IsSharp (projection (singularDiagram F) V) :=
  isSharp_of_kanFibration _ (singular_projection_kan F V hkan)

variable {n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

theorem singular_quotient_sharp
    (hkan : ∀ V : RS m, V.carrier ⊆ U.carrier →
      SSet.modelCategoryQuillen.J.rlp (projection F V)) :
    IsSharp (quotientProjection (singularDiagram F) d I U) :=
  sharp_quotientProjection (singularDiagram F) d I U fun V hV =>
    singular_projection_sharp F V (hkan V hV)

abbrev baseVertex (b : SSet.toTop.obj (F.obj (zeroRS m))) :
    (singularDiagram F).obj (zeroRS m) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm b

end StableAdams.ArithmeticFractureSquare.SharpRetractive
