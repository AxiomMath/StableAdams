module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.RelativeLift

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] StableAdams.SmashingLocalization.symSimplicial
namespace StableAdams.EvenPicardSpectrum
open private C from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily
open private K base unit bar from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.OffBaseInjective
variable (X : SmashPow.PtSSet.{1}) (k : ℕ)

abbrev selfEqRankMonoidBarEdgeImage := SSet.Subcomplex.range (bar X k)

structure EdgeCylinderPointed {Z : SSet.{1}} (g : K X k ⊗ Δ[1] ⟶ Z) (z : Z _⦋0⦌) : Prop where
  zero : SSet.ι₀ ≫ g = SSet.const z
  one : SSet.ι₁ ≫ g = SSet.const z
  unit_value (U : SimplexCategoryᵒᵖ) (α : (Δ[1] : SSet.{1}).obj U) :
    g.app U (unit X k U, α) = (SSet.const (X := K X k) z).app U (unit X k U)

private theorem pointed_base {Z : SSet.{1}} {g : K X k ⊗ Δ[1] ⟶ Z} {z : Z _⦋0⦌}
    (hg : EdgeCylinderPointed X k g z) {n : ℕ} (a : (K X k) _⦋n⦌) (α : (Δ[1] : SSet.{1}) _⦋n⦌)
    (h : (bar X k).app _ (a,α) = base X k _) :
    g.app _ (a,α) = (SSet.const (X := K X k) z).app _ a := by
  rcases (selfEqRankMonoidBarEdgeFamily_base_iff X k a α).mp h with rfl | ⟨j,hj⟩
  · exact hg.unit_value _ _
  · fin_cases j
    · have he : (SSet.ι₀.app _ a).2 = α := SSet.stdSimplex.objEquiv.injective
        (by ext i : 3; exact (SSet.ι₀_app_snd_apply a i).trans (hj i).symm)
      rw [← he]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg.zero _) a
    · have he : (SSet.ι₁.app _ a).2 = α := SSet.stdSimplex.objEquiv.injective
        (by ext i : 3; exact (SSet.ι₁_app_snd_apply a i).trans (hj i).symm)
      rw [← he]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hg.one _) a

private theorem respect {Z : SSet.{1}} {g : K X k ⊗ Δ[1] ⟶ Z} {z : Z _⦋0⦌}
    (hg : EdgeCylinderPointed X k g z) {U : SimplexCategoryᵒᵖ} (a b : (K X k ⊗ Δ[1]).obj U)
    (h : (bar X k).app U a = (bar X k).app U b) : g.app U a = g.app U b := by
  obtain ⟨⟨n⟩⟩ := U
  by_cases hb : (bar X k).app _ a = base X k _
  · exact (pointed_base X k hg a.1 a.2 hb).trans (pointed_base X k hg b.1 b.2 (h ▸ hb)).symm
  · obtain ⟨h₁,h₂⟩ := selfEqRankMonoidBarEdgeFamily_injective_off_base X k h hb
    exact congrArg (g.app _ ·) (Prod.ext h₁ h₂)

private def descVal {A B Z : SSet.{1}} (f : A ⟶ B) (g : A ⟶ Z) {U : SimplexCategoryᵒᵖ}
    (a : (SSet.Subcomplex.range f).obj U) : Z.obj U := g.app _ a.2.choose

private theorem descVal_read {A B Z : SSet.{1}} (f : A ⟶ B) (g : A ⟶ Z)
    (h : ∀ U (a b : A.obj U), f.app U a = f.app U b → g.app U a = g.app U b)
    {U : SimplexCategoryᵒᵖ} (a : (SSet.Subcomplex.range f).obj U) (b : A.obj U)
    (hb : f.app U b = a.1) : descVal f g a = g.app U b :=
  h U _ _ (a.2.choose_spec.trans hb.symm)

private def rangeDesc {A B Z : SSet.{1}} (f : A ⟶ B) (g : A ⟶ Z)
    (h : ∀ U (a b : A.obj U), f.app U a = f.app U b → g.app U a = g.app U b) :
    (SSet.Subcomplex.range f : SSet.{1}) ⟶ Z where
  app U := TypeCat.ofHom (descVal f g (U := U))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun a =>
    (descVal_read f g h _ (A.map θ a.2.choose)
      ((f.naturality_apply θ a.2.choose).trans (congrArg (B.map θ) a.2.choose_spec))).trans
      (g.naturality_apply θ a.2.choose)

def selfEqRankMonoidBarEdgeImage_desc {Z : SSet.{1}} (g : K X k ⊗ Δ[1] ⟶ Z) {z : Z _⦋0⦌}
    (hg : EdgeCylinderPointed X k g z) : (selfEqRankMonoidBarEdgeImage X k : SSet.{1}) ⟶ Z :=
  rangeDesc (bar X k) g (fun _ => respect X k hg)

theorem selfEqRankMonoidBarEdgeImage_desc_read {Z : SSet.{1}} (g : K X k ⊗ Δ[1] ⟶ Z) {z : Z _⦋0⦌}
    (hg : EdgeCylinderPointed X k g z) :
    SSet.Subcomplex.toRange (bar X k) ≫ selfEqRankMonoidBarEdgeImage_desc X k g hg = g :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun a =>
    descVal_read (bar X k) g (fun _ => respect X k hg) _ a rfl)

open MayRectification

theorem selfEqRankMonoidBarEdgeImage_lift (p : ℕ)
    (raw : (C X k).singNerve ⟶ hcNerve.{0,1} NativeCofSpectrum)
    (g : K X k ⊗ Δ[1] ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p)) {z : _}
    (hg : EdgeCylinderPointed X k g z) (hr : g ≫ nativeCentralRawNerve p = bar X k ≫ raw) :
    ∃ a : (C X k).singNerve ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p),
      bar X k ≫ a = g ∧ a ≫ nativeCentralRawNerve p = raw := by
  let A := selfEqRankMonoidBarEdgeImage X k
  let f := selfEqRankMonoidBarEdgeImage_desc X k g hg
  have he := selfEqRankMonoidBarEdgeImage_desc_read X k g hg
  have sq : f ≫ nativeCentralRawNerve p = A.ι ≫ raw := by
    apply (cancel_epi (SSet.Subcomplex.toRange (bar X k))).1
    rw [← Category.assoc, he, ← Category.assoc, SSet.Subcomplex.toRange_ι, hr]
  obtain ⟨a,ha,hr'⟩ := nativeCentralAction_relative_lift p A raw f sq
  refine ⟨a, ?_, hr'⟩
  rw [← SSet.Subcomplex.toRange_ι (bar X k), Category.assoc, ha, he]

end StableAdams.EvenPicardSpectrum
