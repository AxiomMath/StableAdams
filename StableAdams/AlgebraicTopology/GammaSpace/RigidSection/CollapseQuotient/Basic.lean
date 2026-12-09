module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SharpOnUnion
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Pushout
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp
open StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

variable {m n : ℕ} (F : RS m ⥤ SSet.{u})
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

def collapseUnion : (F.obj U).Subcomplex :=
  (collapseIdx d I U).sup (piece F U)

abbrev unionProjection : (collapseUnion F d I U : SSet.{u}) ⟶ F.obj (zeroRS m) :=
  (collapseUnion F d I U).ι ≫ projection F U

abbrev quotient : SSet.{u} :=
  pushout (collapseUnion F d I U).ι (unionProjection F d I U)

abbrev quotientMap : F.obj U ⟶ quotient F d I U := pushout.inl _ _
abbrev quotientSection : F.obj (zeroRS m) ⟶ quotient F d I U := pushout.inr _ _

def quotientProjection : quotient F d I U ⟶ F.obj (zeroRS m) :=
  pushout.desc (projection F U) (𝟙 _) (Category.comp_id _).symm

@[reassoc (attr := simp)]
theorem quotientMap_projection :
    quotientMap F d I U ≫ quotientProjection F d I U = projection F U :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
theorem quotientSection_projection :
    quotientSection F d I U ≫ quotientProjection F d I U = 𝟙 _ :=
  pushout.inr_desc _ _ _

theorem sharp_unionProjection (hsharp : ∀ V : RS m, V.carrier ⊆ U.carrier →
    IsSharp (projection F V)) : IsSharp (unionProjection F d I U) :=
  sharp_finite_rigid_union F U hsharp _ fun _ hc => mem_collapseIdx d I U hc

theorem sharp_quotientProjection (hsharp : ∀ V : RS m, V.carrier ⊆ U.carrier →
    IsSharp (projection F V)) : IsSharp (quotientProjection F d I U) := by
  exact isSharp_of_pushout
    (IsPushout.of_hasPushout (collapseUnion F d I U).ι (unionProjection F d I U))
    (quotientProjection F d I U) (quotientMap_projection F d I U)
    (quotientSection_projection F d I U) rfl (Category.comp_id _)
    (sharp_unionProjection F d I U hsharp) (hsharp U le_rfl)
    (isSharp_of_kanFibration (𝟙 _) (MorphismProperty.rlp_of_isIso _ _))

end StableAdams.ArithmeticFractureSquare.SharpRetractive
