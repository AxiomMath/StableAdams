module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.GammaLiftRigidSections
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRowCospan
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalized straightened object of the row zigzags and of `κ₂`

For a transformation `θ : E₀ ⟶ E`, the row zigzag
`rowS E₀ eU →tS rowS E e ←rigZ rowEN E e₁ →rigTau glDiskRigidSections E e₃` and the source
`rowEN E₀ eU₁` with `z = rigZ E₀ eU₁ eU`, `t₁ = tEN θ eU₁ e₁` (`z_square`):

* `rowS_dsub_zero`: the row `rowS E e` is degreewise subsingleton at grade zero (like
  `glDiskRigidSections_dsub_zero`);
* **`hatRow`**: the normalized straightened object `X̂` of the row zigzag (`nObj`), an object of
  `RigSObj`;
* **`kapRow : hatRow ⟶ glDiskRigidSections E e₃`**, the descended map `κ̂` (`nKapHom`), with section
  maps `nKappa` (`kapRow_φ`);
* **`srcRow : rowEN E₀ eU₁ ⟶ hatRow`** (`nSrcHom`) and **`isEquiv_srcRow`**: it is an equivalence
  given `ZWeak E₀` and the equivalence `rigZ E e₁ e`;
* **`srcRow_kapRow`**: `srcRow ≫ kapRow = rigTau E₀ eU₁ eU₃ ≫ tGL θ eU₃ e₃` in `RigSObj`: the map
  `κ̂` composed with the source comparison is the map `τ̃_{E₀} ≫ θ_GL`;
* for `κ₂` (`θ = unitTop p`): `hatRow2`, `kapRow2`, `srcRow2`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem rowS_dsub_zero {E : LFTSimp ⥤ SSet.{1}} (e : Vtx E) (n : ℕ) (V : RS n) :
    DSub (((rowS E e).X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V) :=
  dsub_collapse rfl _

section Generic

variable {E₀ E : LFTSimp ⥤ SSet.{1}} (θ : E₀ ⟶ E) (eU eU₁ eU₃ : Vtx E₀) (e₁ e e₃ : Vtx E)

/-- **The normalized straightened object of the row zigzag.** -/
abbrev hatRow : RigSObj.{1} := nObj (tS θ eU e) (rigZ E e₁ e)

/-- **The descended paper map** `κ̂ : X̂ ⟶ glDiskRigidSections E e₃`. -/
abbrev kapRow : hatRow θ eU e₁ e ⟶ glDiskRigidSections E e₃ :=
  nKapHom (tS θ eU e) (rigZ E e₁ e) (rigTau E e₁ e₃) (fun _ S => glDiskRigidSections_dsub_zero e₃ rfl S)

/-- **The source comparison** `s : rowEN E₀ eU₁ ⟶ X̂`. -/
abbrev srcRow : rowEN E₀ eU₁ ⟶ hatRow θ eU e₁ e :=
  nSrcHom (tS θ eU e) (rigZ E e₁ e) (rigZ E₀ eU₁ eU) (tEN θ eU₁ e₁) (z_square θ eU₁ eU e₁ e)

theorem kapRow_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from kapRow θ eU e₁ e e₃).φ n I S =
      (nKappa (f₀ := tS θ eU e) (g₀ := rigZ E e₁ e) (rigTau E e₁ e₃) n I
        (zeroDSub (fun _ S => glDiskRigidSections_dsub_zero e₃ rfl S) n I)).app S := rfl

/-- **The source comparison of the row zigzag is an equivalence of `RigSObj`.** -/
theorem isEquiv_srcRow (hz₀ : ZWeak E₀) (hzE : RigSObj.IsEquiv (rigZ E e₁ e)) :
    RigSObj.IsEquiv (srcRow θ eU eU₁ e₁ e) :=
  isEquiv_nSrcHom _ _ _ _ _ (isEquiv_rigZ hz₀ eU₁ eU) hzE (rowS_dsub_zero eU) (rowS_dsub_zero e)

/-- **`κ̂ ∘ s` is the actual map `τ̃_{E₀} ≫ θ_GL`** in `RigSObj`. -/
theorem srcRow_kapRow :
    srcRow θ eU eU₁ e₁ e ≫ kapRow θ eU e₁ e e₃ = rigTau E₀ eU₁ eU₃ ≫ tGL θ eU₃ e₃ :=
  (nSrcHom_nKapHom _ _ _ _ _ _ _).trans (tau_square θ eU₁ eU₃ e₁ e₃)

end Generic

/-! ### `κ₂` -/

section Two

variable (p : ℕ) [Fact p.Prime] (eT eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- The normalized straightened object of `κ₂`. -/
abbrev hatRow2 : RigSObj.{1} := hatRow (unitTop p) eT eR₁ eR

/-- The descended `κ₂`. -/
abbrev kapRow2 : hatRow2 p eT eR₁ eR ⟶ glDiskRigidSections _ eR₃ := kapRow (unitTop p) eT eR₁ eR eR₃

/-- The source comparison of `κ₂`. -/
abbrev srcRow2 : rowEN _ eT₁ ⟶ hatRow2 p eT eR₁ eR := srcRow (unitTop p) eT eT₁ eR₁ eR

end Two

end StableAdams.ArithmeticFractureSquare.ModP.Et
