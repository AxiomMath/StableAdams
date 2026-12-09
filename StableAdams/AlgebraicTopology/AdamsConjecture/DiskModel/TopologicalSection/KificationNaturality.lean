module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Naturality of the `k`-ification identification `Sing (kY) ≅ Sing Y`

* `singKify_natural`: `Sing (kY) ≅ Sing Y` is natural for realizations of simplicial maps;
* `kifyIso_square`: the generic transport of a realized square through the `k`-ification identifications, and
  `topGLMayIso_eq`, the unfolded identification; the raising and lowering squares are `topGLMayIso_raise_sq` and
  `topGLMayIso_lower_sq`.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType AnalyticMiddle StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- `Sing (kY) ⟶ Sing Y` is natural for realizations of maps of simplicial spaces. -/
theorem singKify_natural {Z Z' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (φ : Z ⟶ Z') :
    singKifyMap (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z)) ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ)) =
      TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.kmap φ)) ≫ singKifyMap (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z')) :=
  (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
    (ConcreteCategory.hom_ext _ _ fun _ => rfl)).trans (TopCat.toSSet.map_comp _ _))

variable {n : ℕ} (I : Vec n)

/-- Generic transport of a square through the `k`-ification identifications. -/
theorem kifyIso_square {Z₁ Z₂ : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {Y₁ Y₂ : Type} [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] (φ : Z₁ ⟶ Z₂) (l₁ : StableAdams.SimplicialSpaceRealization.Qk Z₁ ≃ₜ Y₁) (l₂ : StableAdams.SimplicialSpaceRealization.Qk Z₂ ≃ₜ Y₂)
    (g : C(Y₁, Y₂)) (hl : ∀ x, l₂ (StableAdams.SimplicialSpaceRealization.kmap φ x) = g (l₁ x)) :
    TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ)) ≫
        ((singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z₂))).symm ≪≫ TopCat.toSSet.mapIso (TopCat.isoOfHomeo l₂)).hom =
      ((singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z₁))).symm ≪≫ TopCat.toSSet.mapIso (TopCat.isoOfHomeo l₁)).hom ≫
        TopCat.toSSet.map (TopCat.ofHom g) := by
  have s1 : TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.map φ)) ≫ (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z₂))).inv =
      (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q Z₁))).inv ≫ TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.kmap φ)) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact singKify_natural φ
  have s2 : TopCat.toSSet.map (TopCat.ofHom (StableAdams.SimplicialSpaceRealization.kmap φ)) ≫ TopCat.toSSet.map (TopCat.isoOfHomeo l₂).hom =
      TopCat.toSSet.map (TopCat.isoOfHomeo l₁).hom ≫ TopCat.toSSet.map (TopCat.ofHom g) :=
    (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map
      (ConcreteCategory.hom_ext _ _ fun x => hl x)).trans (TopCat.toSSet.map_comp _ _))
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, s1, Category.assoc, s2, Category.assoc]

/-- `topGLMayIso` unfolded. -/
theorem topGLMayIso_eq (S : RS n) : topGLMayIso n I S =
    (singKifyIso (TopCat.of (StableAdams.SimplicialSpaceRealization.Q (anSO (rigN fixedDGL (vecI I) (nz S.carrier)))))).symm ≪≫
      TopCat.toSSet.mapIso (TopCat.isoOfHomeo (realizedDGL_rigidRealLeg (vecI I) (nz S.carrier))) := rfl

end StableAdams.ArithmeticFractureSquare.ModP.Et
