module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberwiseEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

structure Sectioned (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) where
  underlying : RigSObj.{u}
  property : SectionedGammaSpace.IsSectioned X underlying

namespace Sectioned

variable {X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}}

def Hom (A B : Sectioned X) :=
  {f : A.underlying ⟶ B.underlying // Fibrewise.IsRigidEquivalence f}

instance : Category (Sectioned X) where
  Hom := Hom
  id A := ⟨𝟙 A.underlying, Fibrewise.isRigidEquivalence_id _⟩
  comp f g := ⟨f.val ≫ g.val, f.property.comp g.property⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

end Sectioned
end StableAdams.SectionedSmashFibration
