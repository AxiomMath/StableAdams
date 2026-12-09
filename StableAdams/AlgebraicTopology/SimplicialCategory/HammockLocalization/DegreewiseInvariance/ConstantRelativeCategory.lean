module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.CoefficientFamily
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.RelativeHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant simplicial relative category in the codomain

Clause "this includes the constant simplicial relative category in the codomain" of
`degreewise-hammock-relative-homotopy-invariance`: an ordinary category `B` with a wide
subcategory `V` is a constant simplicial relative category (`ConstSC B`, hom simplicial sets the
constant simplicial sets `B(X, Y)`, marking `constMarking V` equal to `V` in every degree), and the
main theorem applies verbatim with it as codomain
(`degreewise_hammock_relative_homotopy_invariance_const`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

/-- An ordinary category regarded as a constant simplicial category. -/
def ConstSC (B : Type u) : Type u := B

variable {B : Type u} [Category.{u} B]

instance : Category.{u} (ConstSC B) := inferInstanceAs (Category B)

/-- The constant hom simplicial sets. -/
def constHom (X Y : ConstSC B) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (X ⟶ Y)

noncomputable instance : SimplicialCategory (ConstSC B) where
  Hom X Y := constHom X Y
  id X := { app _ := TypeCat.ofHom fun _ => 𝟙 X, naturality _ _ _ := rfl }
  comp X Y Z := { app _ := TypeCat.ofHom fun w => w.1 ≫ w.2, naturality _ _ _ := rfl }
  id_comp X Y := by
    ext n w
    exact Category.id_comp (show X ⟶ Y from w)
  comp_id X Y := by
    ext n w
    exact Category.comp_id (show X ⟶ Y from w)
  assoc X Y Z T := by
    ext n w
    exact Category.assoc _ _ _
  homEquiv {X Y} := (SSet.unitHomEquiv (constHom X Y)).symm
  homEquiv_id X := by
    ext n w
    rfl
  homEquiv_comp f g := by
    ext n w
    rfl

/-- The constant degreewise marking by a wide subcategory `V ⊆ B`. -/
def constMarking (V : MorphismProperty B) [V.IsMultiplicative] : DegMarking (ConstSC B) where
  U _ := V
  mult _ := inferInstanceAs V.IsMultiplicative
  compat _ _ _ _ h := h

variable {C : Type u} [Category.{u} C] [SimplicialCategory C] {M : DegMarking C}
  (V : MorphismProperty B) [V.IsMultiplicative]

/-- **The main theorem with the constant simplicial relative category `(B, V)` in the codomain.** -/
theorem degreewise_hammock_relative_homotopy_invariance_const (F : RelSF M (constMarking V))
    (hbij : Function.Bijective F.obj)
    (hUV : ∀ a b : C, SSetW.IsWeakEquivalence ((markedSFun F).app a b))
    (hA : ∀ x y : C, SSetW.IsWeakEquivalence (F.hom x y)) (x y : C) :
    SSetW.IsWeakEquivalence (diag.map (HqMap F x y)) :=
  degreewise_hammock_relative_homotopy_invariance F hbij hUV hA x y

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
