module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.TensorAssociativity
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting

@[expose] public section

/-!
# Top values under a map of relative nerves

For a natural transformation `φ : Y ⟶ Y'` of diagrams `B ⥤ SSet`, the top value of the image
`mapY φ t` of a simplex `t` of the relative nerve of `Y` is the image under `φ` of the top value of
`t` (`topv_mapY`).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet MorphismProperty

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

/-! ### The top value of a pushed simplex -/

section Generic

variable {B : Type u} [SmallCategory B] {Y Y' : B ⥤ SSet.{u}}

/-- **The top value of a pushed simplex.** -/
lemma topv_mapY (φ : Y ⟶ Y') {m : ℕ} (t : Simp Y m) : topv (mapY φ t) = (φ.app _).app _ (topv t) := by
  change ((t.y Finset.univ Finset.univ_nonempty ≫ φ.app _ ≫ tr Y' t.b (Fin.le_last _)).app _) _ =
    ((t.y Finset.univ Finset.univ_nonempty ≫ tr Y t.b (Fin.le_last _) ≫ φ.app _).app _) _
  have hn : φ.app (t.b.obj (Finset.univ.max' Finset.univ_nonempty)) ≫ tr Y' t.b (Fin.le_last _) =
      tr Y t.b (Fin.le_last _) ≫ φ.app (t.b.obj (Fin.last m)) := (φ.naturality _).symm
  rw [hn]

end Generic

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
