module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.Cylinder
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherence of the ordered Γ interval cocone

Forward cylinder maps preserve composition, every interval restriction, and the
literal ordered endpoint-to-base equations in the existing Γ tensor model.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual endpoint inclusion is natural in the Γ base. -/
theorem gammaEndpoint_natural {B B' : GammaSpace.{u}} (i : B ⟶ B') (e : Fin 2) :
    gammaEndpoint B e ≫ tensMapL i interval = i ≫ gammaEndpoint B' e :=
  gamma_hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    Pointed.Hom.ext (funext fun _ => rfl)

/-- Inclusion of an ordered Boolean label into the actual two-point Γ tensor. -/
def gammaTwoInclusion (B : GammaSpace.{u}) (e : Bool) : B ⟶ tensObj B twoPoints :=
  ObjectProperty.homMk {
    app _ := {
      app _ := ⟨fun x => PointedSmash.mk x (some (ULift.up e)), PointedSmash.mk_point_left _⟩
      naturality _ _ _ := Pointed.Hom.ext (funext fun _ => rfl) }
    naturality _ _ _ := NatTrans.ext <| funext fun _ => Pointed.Hom.ext (funext fun _ => rfl) }

/-- The two-point inclusion followed by its span map is the ordered interval endpoint. -/
theorem gammaTwoInclusion_ends (B : GammaSpace.{u}) (e : Bool) :
    gammaTwoInclusion B e ≫ tensMapR B ends =
      gammaEndpoint B (if e then 1 else 0) := by
  cases e <;> exact gamma_hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    Pointed.Hom.ext (funext fun _ => rfl)

/-- The ordered two-point descent chooses the corresponding actual base arrow. -/
theorem gammaTwoInclusion_desc {B C : GammaSpace.{u}} (a b : B ⟶ C) (e : Bool) :
    gammaTwoInclusion B e ≫ endptGamma a b = if e then b else a := by
  cases e <;> exact gamma_hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    Pointed.Hom.ext (funext fun _ => rfl)

/-- The ordered Γ interval endpoints land at the prescribed base maps of its pushout. -/
theorem gammaHomotopy_endpoint {B C : GammaSpace.{u}} (a b : B ⟶ C) (e : Bool) :
    gammaEndpoint B (if e then 1 else 0) ≫ gammaHomotopy a b =
      (if e then b else a) ≫ gammaBase a b := by
  rw [← gammaTwoInclusion_ends B e, Category.assoc,
    show tensMapR B ends ≫ gammaHomotopy a b =
      endptGamma a b ≫ gammaBase a b from pushout.condition,
    ← Category.assoc, gammaTwoInclusion_desc]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
