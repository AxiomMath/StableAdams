module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.CylinderCocone
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension of an actual Γ interval homotopy

Both ordered endpoint equations construct a map from the literal Γ pushout.
Its base and full interval are preserved by the already bound Segal comparison.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The two actual Boolean inclusions jointly determine a map out of the Γ tensor. -/
theorem gammaTwo_hom_ext {B D : GammaSpace.{u}} {f g : tensObj B twoPoints ⟶ D}
    (h : ∀ e : Bool, gammaTwoInclusion B e ≫ f = gammaTwoInclusion B e ≫ g) :
    f = g := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | ⟨_ | _⟩
  · change ((f.hom.app S).app k).toFun
        (PointedSmash.mk x ((PtSSet.plus.obj twoPoints).obj k).point) =
      ((g.hom.app S).app k).toFun
        (PointedSmash.mk x ((PtSSet.plus.obj twoPoints).obj k).point)
    rw [PointedSmash.mk_point_right]
    exact ((f.hom.app S).app k).map_point.trans ((g.hom.app S).app k).map_point.symm
  · exact congrFun (congrArg Pointed.Hom.toFun
      (congrArg (fun m : B ⟶ D => (m.hom.app S).app k) (h false))) x
  · exact congrFun (congrArg Pointed.Hom.toFun
      (congrArg (fun m : B ⟶ D => (m.hom.app S).app k) (h true))) x

variable {B C D : GammaSpace.{u}} (a b : B ⟶ C) (j : C ⟶ D)
  (H : tensObj B interval ⟶ D)
  (h₀ : gammaEndpoint B 0 ≫ H = a ≫ j)
  (h₁ : gammaEndpoint B 1 ≫ H = b ≫ j)

include h₀ h₁

/-- Both actual endpoint equations give the entire two-point span equation. -/
theorem gammaHomotopy_cocone :
    tensMapR B ends ≫ H = endptGamma a b ≫ j := by
  apply gammaTwo_hom_ext
  intro e
  rw [← Category.assoc, gammaTwoInclusion_ends,
    ← Category.assoc, gammaTwoInclusion_desc]
  cases e
  · exact h₀
  · exact h₁

/-- The pushout extension constructed from the supplied homotopy and its endpoints. -/
def gammaHomotopyExtension : gammaCylinder a b ⟶ D :=
  pushout.desc H j (gammaHomotopy_cocone a b j H h₀ h₁)

/-- The constructed extension restricts to the actual base map. -/
theorem gammaHomotopyExtension_base :
    gammaBase a b ≫ gammaHomotopyExtension a b j H h₀ h₁ = j :=
  pushout.inr_desc _ _ _

/-- The constructed extension retains the entire supplied interval map. -/
theorem gammaHomotopyExtension_interval :
    gammaHomotopy a b ≫ gammaHomotopyExtension a b j H h₀ h₁ = H :=
  pushout.inl_desc _ _ _

/-- Segal comparison preserves the base of a general homotopy extension. -/
theorem comparison_homotopyExtension_base :
    base (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫
        (comparison a b ≫ GammaSpace.nablaMap (gammaHomotopyExtension a b j H h₀ h₁)) =
      GammaSpace.nablaMap j := by
  rw [← Category.assoc, comparison_base]
  change nablaFunctor.map (gammaBase a b) ≫
    nablaFunctor.map (gammaHomotopyExtension a b j H h₀ h₁) = nablaFunctor.map j
  rw [← Functor.map_comp, gammaHomotopyExtension_base]

/-- Segal comparison retains every point of the supplied nonconstant homotopy. -/
theorem comparison_homotopyExtension_interval :
    homotopy (GammaSpace.nablaMap a) (GammaSpace.nablaMap b) ≫
        (comparison a b ≫ GammaSpace.nablaMap (gammaHomotopyExtension a b j H h₀ h₁)) =
      nablaTensInv B interval ≫ GammaSpace.nablaMap H := by
  rw [← Category.assoc, comparison_interval, Category.assoc]
  change nablaTensInv B interval ≫
    (nablaFunctor.map (gammaHomotopy a b) ≫
      nablaFunctor.map (gammaHomotopyExtension a b j H h₀ h₁)) = _
  rw [← Functor.map_comp, gammaHomotopyExtension_interval]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
