module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.RegularBar
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The CGWH internal-category bars as KBar bars (model comparison)

The principalization bars are `StableAdams.SectionedFibrationClassification.ContArrowCat`s (compactly generated weak Hausdorff object and arrow
spaces); the singular contraction is stated for
`StableAdams.SectionedFibrationClassification.KBar.KArrowCat`s (compactly generated; no separation axiom). This file supplies the comparison on the shared data, forgetting only the weak-Hausdorff witnesses:

* `toKCat A`: the forgetful map on categories (the same object/arrow spaces, topologies and
  structure maps);
* `singCmp A : A.singNerve ≅ (toKCat A).singNerve`: the identity on every level
  (`singCmp_hom_apply`);
* `kRight α`, `kLeft β`: the same action and multiplication as `KBar` actions; `toKCat_twoSidedCat`:
  `toKCat (B(X, G, Y)) = B_k(X, G, Y)`;
* the regular bar: `kLeft_leftReg`, `toKCat_regBar`, `regSingCmp`, and the KBar augmentation,
  section and contraction of `kRight α` (`kAugFunctor`, `kSecFunctor`, `kContraction`, `kBarAug`,
  `kBarSec`).

The weak-Hausdorff and compact-generation witnesses of the `ContRightAction` are used only to *have* the CGWH
object; nothing here is added to the k-space statement of the contraction.
-/

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SimplicialSpaceRealization

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

/-! ### The forgetful maps -/

/-- **`ContArrowCat → KArrowCat`**, forgetting the weak-Hausdorff witnesses. -/
def toKCat (A : ContArrowCat.{u}) : KBar.KArrowCat.{u} where
  toArrowCat := A.toArrowCat
  topOb := A.topOb
  topMor := A.topMor
  cgOb := A.cgOb
  cgMor := A.cgMor
  continuous_src := A.continuous_src
  continuous_tgt := A.continuous_tgt
  continuous_ident := A.continuous_ident
  continuous_comp := A.continuous_comp

variable {A B : ContArrowCat.{u}}

variable (A) in
/-- **The comparison of singular nerves** `diag Sing N A ≅ diag Sing N (toKCat A)`. -/
def singCmp : A.singNerve ≅ (toKCat A).singNerve := Iso.refl _

theorem singCmp_hom_apply (Δ : SimplexCategoryᵒᵖ) (σ : A.singNerve.obj Δ) : (singCmp A).hom.app Δ σ = σ := rfl

/-! ### The two-sided bar -/

section TwoSided

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]

/-- A CGWH right action as a KBar right action: the same action and multiplication. -/
def kRight (α : ContRightAction X G) : KBar.KRightAction X G where
  act := α.act
  act_one := α.act_one
  act_mul := α.act_mul
  continuous_mul := α.continuous_mul
  continuous_act := α.continuous_act

/-- A CGWH left action as a KBar left action. -/
def kLeft (β : ContLeftAction G Y) : KBar.KLeftAction G Y where
  act := β.act
  one_act := β.one_act
  mul_act := β.mul_act
  continuous_act := β.continuous_act

variable (α : ContRightAction X G) (β : ContLeftAction G Y)

theorem toKCat_twoSidedCat : toKCat (α.twoSidedCat β) = (kRight α).twoSidedCat (kLeft β) := rfl

end TwoSided

/-! ### The regular bar -/

section Regular

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G] (α : ContRightAction X G)

theorem kLeft_leftReg : kLeft (leftReg α) = (kRight α).leftRegular := rfl

theorem toKCat_regBar : toKCat (regBar α) = (kRight α).regBar := rfl

/-- The KBar augmentation functor `(v, h) ↦ v h`, with the compact generation of `X`. -/
abbrev kAugFunctor := @KBar.KRightAction.augFunctor X G _ _ _ (kRight α) α.cgX
/-- The KBar section functor `v ↦ (v, 1)`. -/
abbrev kSecFunctor := @KBar.KRightAction.secFunctor X G _ _ _ (kRight α) α.cgX
/-- The KBar contraction `(v, h, 1)`. -/
abbrev kContraction := @KBar.KRightAction.contraction X G _ _ _ (kRight α) α.cgX
/-- The KBar augmentation `diag Sing B(X, G, G) → Sing X`. -/
abbrev kBarAug := @KBar.KRightAction.barAug X G _ _ _ (kRight α) α.cgX
/-- The KBar section `Sing X → diag Sing B(X, G, G)`. -/
abbrev kBarSec := @KBar.KRightAction.barSec X G _ _ _ (kRight α) α.cgX

/-- **The singular regular bars** `diag Sing B(X, G, G)`. -/
def regSingCmp : (regBar α).singNerve ≅ ((kRight α).regBar).singNerve := singCmp _

variable {X' G' : Type u} [TopologicalSpace X'] [TopologicalSpace G'] [Monoid G'] {α' : ContRightAction X' G'}

end Regular

end StableAdams.ConnectiveComplexKTheory.Principalization
