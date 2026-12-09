module

public import Mathlib.AlgebraicTopology.ModelCategory.Over
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.ModelCategory.Transport
public import StableAdams.AlgebraicTopology.HomotopyLimit.RetractiveBar.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The detected under-over model structure on `Ret_B`

* `retToUnder`, `underToRet`, **`retEquivUnder`**: `Ret_B ≌ Under_{Over B}(B --𝟙--> B)`;
* `underEquivOpOver`, `retEquiv`: `Ret_B ≌ (Over_{(Over B)ᵒᵖ}(op B))ᵒᵖ`;
* **`modelCategoryRet`**: the model structure on `Ret_B` whose cofibrations, fibrations and weak equivalences are
  exactly those of the underlying simplicial maps in the Kan–Quillen model structure
  (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory`), obtained by `ModelCategory.transport` of Mathlib's over-category and
  opposite model structures (the three detection identities hold by `rfl`).
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RetBar

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {B : SSet.{0}}

/-- The base object `B --𝟙--> B` of `Over B`. -/
abbrev baseOver (B : SSet.{0}) : Over B := Over.mk (𝟙 B)

/-- `Ret_B` as the under category of `Over B` at the identity. -/
def retToUnder : Ret B ⥤ Under (baseOver B) where
  obj X := Under.mk (Over.homMk X.s X.sp : baseOver B ⟶ Over.mk X.p)
  map f := Under.homMk (Over.homMk f.f f.hp) (Over.OverMorphism.ext f.hs)

/-- The inverse functor. -/
def underToRet : Under (baseOver B) ⥤ Ret B where
  obj Y := ⟨Y.right.left, Y.hom.left, Y.right.hom, by simp⟩
  map g := ⟨g.right.left, congrArg (fun φ => φ.left) (Under.w g), Over.w g.right⟩

/-- **`Ret_B ≌ Under_{Over B}(B)`.** -/
def retEquivUnder : Ret B ≌ Under (baseOver B) :=
  CategoryTheory.Equivalence.mk retToUnder underToRet
    (NatIso.ofComponents (fun X => Iso.refl _) (fun f => hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)))
    (NatIso.ofComponents (fun Y => Under.isoMk (Over.isoMk (Iso.refl _))) (fun g => by
      ext
      simp [retToUnder, underToRet]))

/-- `Under X ≌ (Over (op X))ᵒᵖ`. -/
def underEquivOpOver {C : Type*} [Category C] (X : C) : Under X ≌ (Over (op X))ᵒᵖ :=
  (opOpEquivalence (Under X)).symm.trans (Over.opEquivOpUnder X).op.symm

/-- `Ret_B ≌ (Over_{(Over B)ᵒᵖ} (op B))ᵒᵖ`, the opposite of an over category of the opposite model category. -/
def retEquiv (B : SSet.{0}) : Ret B ≌ (Over (op (baseOver B)))ᵒᵖ :=
  retEquivUnder.trans (underEquivOpOver _)

/-- Cofibrations of `Ret_B`: underlying cofibrations (monos). -/
instance : CategoryWithCofibrations (Ret B) := ⟨fun _ _ f => cofibrations SSet.{0} f.f⟩
/-- Fibrations of `Ret_B`: underlying Kan fibrations. -/
instance : CategoryWithFibrations (Ret B) := ⟨fun _ _ f => fibrations SSet.{0} f.f⟩
/-- Weak equivalences of `Ret_B`: underlying Kan–Quillen weak equivalences. -/
instance : CategoryWithWeakEquivalences (Ret B) := ⟨fun _ _ f => weakEquivalences SSet.{0} f.f⟩

/-- **The detected under-over model structure on `Ret_B`**: cofibrations, fibrations and weak equivalences
are those of the underlying simplicial maps (Kan–Quillen), transported from Mathlib's over-category and
opposite model structures along `retEquiv`. -/
instance modelCategoryRet : ModelCategory (Ret B) :=
  ModelCategory.transport (retEquiv B) rfl rfl rfl

end StableAdams.ArithmeticFractureSquare.RetBar
