module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.EvaluationNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid diagram of the actual auxiliary bars and the evaluation as a natural transformation

* `discMap_singIso`: naturality of the identification `B_sing(disc F) ≅ Sing F` in continuous maps;
* **`rigidDiagram A X I`**: the functor on rigid subsets `S ↦ diag Sing B(V_I(S) × H_I^±, M^I × H_I^±, P_I)`, with the
  actual rigid structure maps `rigBarMap` (strict identities and composition);
* **`rigidEvalNat`**: the actual evaluation `Π` as a natural transformation into `S ↦ Sing E_I(S)`.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

/-- **Naturality of `B_sing(disc F) ≅ Sing F`.** -/
theorem discMap_singIso {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T'] [UCompactlyGeneratedSpace.{u} T]
    [UCompactlyGeneratedSpace.{u} T'] (f : C(T, T')) :
    (discMap f).singNerveMap ≫ (discCat.singIso inferInstance).hom =
      (discCat.singIso inferInstance).hom ≫ TopCat.toSSet.map (TopCat.ofHom f) := by
  ext Δ σ
  apply ((TopCat.of T').toSSetObjEquiv Δ).injective
  ext w
  rfl

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)

/-- **The rigid diagram of the actual auxiliary bars.** -/
def rigidDiagram : RS m ⥤ SSet.{u} where
  obj S := (rigidBar A X I S).singNerve
  map g := (rigBarMap A X I g).functor.singNerveMap
  map_id S := by
    rw [rigBarMap_functor_id, KArrowFunctor.singNerveMap_id]
  map_comp f g := by
    rw [rigBarMap_functor_comp, KArrowFunctor.singNerveMap_comp]

/-- **The actual evaluation as a natural transformation of rigid diagrams.** -/
def rigidEvalNat : rigidDiagram A X I ⟶ sections A.X m I ⋙ TopCat.toSSet where
  app S := rigidEvalAug A X I S
  naturality S T g := by
    change (rigBarMap A X I g).functor.singNerveMap ≫ rigidEvalAug A X I T =
      rigidEvalAug A X I S ≫ TopCat.toSSet.map ((sections A.X m I).map g)
    have h := rigidEval_rigid_singNerve A X I g
    simp only [rigidEvalAug, evalAug, ← Category.assoc] at h ⊢
    rw [h]
    simp only [Category.assoc]
    rw [discMap_singIso]
    rfl

end StableAdams.SectionedFibrationClassification.CBar
