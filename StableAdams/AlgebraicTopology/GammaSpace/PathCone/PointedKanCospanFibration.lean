module

public import StableAdams.AlgebraicTopology.GammaSpace.PathCone.PointedKanCospan
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit

@[expose] public section

/-!
# The forgetful functors of pointed simplicial sets preserve binary products and terminal objects

Instances: the forgetful functor `PtSSet.forgetPt` from pointed types to types and the induced
forgetful functor `PtSSet.toSSet` from pointed simplicial sets to simplicial sets preserve limits of
shape `Discrete WalkingPair` and `Discrete PEmpty`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone

open PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal (collapse1)

instance : PreservesLimitsOfShape (Discrete WalkingPair) PtSSet.forgetPt.{u} :=
  preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
    forget Pointed.{u} ≅ PtSSet.forgetPt)

instance : PreservesLimitsOfShape (Discrete WalkingPair) PtSSet.toSSet.{u} := by
  change PreservesLimitsOfShape (Discrete WalkingPair)
    ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  infer_instance

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) PtSSet.forgetPt.{u} :=
  preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
    forget Pointed.{u} ≅ PtSSet.forgetPt)

instance : PreservesLimitsOfShape (Discrete PEmpty.{1}) PtSSet.toSSet.{u} := by
  change PreservesLimitsOfShape (Discrete PEmpty.{1})
    ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  infer_instance

variable (Z : PtSSet.{u})

end StableAdams.GammaSpaceHomotopyTheory.PointedTwoPathCone.PtCone

end
