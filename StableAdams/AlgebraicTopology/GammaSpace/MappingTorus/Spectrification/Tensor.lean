module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal spectrification and the literal spectrum tensor

The degreewise identity comparison respects the ordered sphere structure maps and
is natural in both the Γ-space and the simplicial parameter.

The construction extends the universe-zero comparison to arbitrary universes, using the
same `BFGamma.tensObj`, `GammaSpace.nabla`, and `Spectrum.tensor` models.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Identity components from the spectrified Γ tensor to the spectral tensor. -/
def nablaTensLevel (B : GammaSpace.{u}) (K : SSet.{u}) (n : ℕ) :
    ((tensObj B K).nabla).E n ⟶ (Spectrum.tensor B.nabla K).E n where
  app _ := 𝟙 _
  naturality _ _ _ := PointedSmash.hom_ext fun _ _ => rfl

/-- Identity components in the opposite direction. -/
def nablaTensLevelInv (B : GammaSpace.{u}) (K : SSet.{u}) (n : ℕ) :
    (Spectrum.tensor B.nabla K).E n ⟶ ((tensObj B K).nabla).E n where
  app _ := 𝟙 _
  naturality _ _ _ := PointedSmash.hom_ext fun _ _ => rfl

/-- The degreewise comparison commutes with the actual spectrum structure maps. -/
theorem nablaTensLevel_structure (B : GammaSpace.{u}) (K : SSet.{u}) (n : ℕ) :
    ((tensObj B K).nabla).σ n ≫ nablaTensLevel B K (n + 1) =
      PtSSet.smashMap (𝟙 ptCircle) (nablaTensLevel B K n) ≫
        (Spectrum.tensor B.nabla K).σ n :=
  NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl

/-- Spectrification-to-tensor comparison, with the structure-map square proved. -/
def nablaTensHom (B : GammaSpace.{u}) (K : SSet.{u}) :
    (tensObj B K).nabla ⟶ Spectrum.tensor B.nabla K :=
  ⟨nablaTensLevel B K, nablaTensLevel_structure B K⟩

/-- Tensor-to-spectrification comparison, with the ordered structure maps unchanged. -/
def nablaTensInv (B : GammaSpace.{u}) (K : SSet.{u}) :
    Spectrum.tensor B.nabla K ⟶ (tensObj B K).nabla :=
  ⟨nablaTensLevelInv B K, fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

/-- Spectrification of the actual pointwise Γ tensor is the literal spectral tensor. -/
def nablaTensIso (B : GammaSpace.{u}) (K : SSet.{u}) :
    (tensObj B K).nabla ≅ Spectrum.tensor B.nabla K where
  hom := nablaTensHom B K
  inv := nablaTensInv B K
  hom_inv_id := Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ => rfl
  inv_hom_id := Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ => rfl

/-- Naturality of the comparison in the full simplicial parameter. -/
theorem nablaTens_natural_right (B : GammaSpace.{u}) {K L : SSet.{u}} (j : K ⟶ L) :
    GammaSpace.nablaMap (tensMapR B j) ≫ nablaTensHom B L =
      nablaTensHom B K ≫ Spectrum.tensorMapRight B.nabla j :=
  Spectrum.hom_ext fun _ => NatTrans.ext <| funext fun _ =>
    PointedSmash.hom_ext fun _ _ => rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
