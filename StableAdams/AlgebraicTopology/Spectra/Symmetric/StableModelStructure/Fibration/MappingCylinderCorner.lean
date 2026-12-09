module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMapHomotopyCartesian
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mapping-cylinder corner maps in general, and `J_p`-injective maps

* `cornerMap_cylIncl_iff`: for `f : A ⟶ B` between projectively cofibrant spectra and a level
  fibration `q : E ⟶ Y` with level-Kan `Y`, the corner map of `Map(cylIncl f, q)` is a trivial
  Kan fibration iff the square `Map(B, E) → Map(A, E)` over `Map(B, Y) → Map(A, Y)` (restriction
  along `f`) is homotopy cartesian.
* `rlp_genJp_iff_hc_of_levelKan`: `J_p`-injective maps into level-Kan spectra are the level
  fibrations whose adjoint structure squares are homotopy cartesian and whose degree squares
  `Map(F_n C, -) → Map(F_n C_s, -)` (restriction along `F_n d_s`, `s > 0` prime to `p`) are
  homotopy cartesian.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- The degree square of `q` along `f`: `Map(B, q)` over `Map(A, q)`, restriction along `f`, on
underlying simplicial sets. -/
def IsMapSquareHC {A B E Y : SymmetricSpectrum} (f : A ⟶ B) (q : E ⟶ Y) : Prop :=
  IsHomotopyCartesian sSetFact ((MapG.obj (op A)).map q).right ((MapG.map f.op).app Y).right
    ((MapG.map f.op).app E).right ((MapG.obj (op B)).map q).right (mapG_nat_right f q)

/-- **Corner maps of mapping cylinders.** -/
theorem cornerMap_cylIncl_iff {A B E Y : SymmetricSpectrum} (f : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) (hB : genI.rlp.llp (initial.to B)) (q : E ⟶ Y)
    (hq : levelF q) (hY : IsLevelKan Y) :
    SSet.modelCategoryQuillen.I.rlp (cornerMap (cylIncl f) q) ↔ IsMapSquareHC f q := by
  have hE : IsLevelKan E := isLevelKan_of_levelF q hq hY
  have hc : genI.rlp.llp (cylIncl f) := cylIncl_cof f hA hB
  rw [cornerMap, cornerMap_rlpI_iff_hc (cylIncl f) hc hA q hq]
  have hf : ∀ X : SymmetricSpectrum, ((MapG.map f.op).app X).right =
      ((MapG.map (cylRetr f).op).app X).right ≫ ((MapG.map (cylIncl f).op).app X).right :=
    fun X => by rw [← mapG_comp_right, cylIncl_cylRetr]
  rw [IsMapSquareHC, hc_congr_left ((MapG.obj (op A)).map q).right
    ((MapG.map f.op).app Y).right ((MapG.map (cylIncl f).op).app Y).right
    ((MapG.map f.op).app E).right ((MapG.obj (op B)).map q).right
    ((MapG.map (cylIncl f).op).app E).right ((MapG.obj (op (Cyl f))).map q).right
    (mapG_nat_right f q) (mapG_nat_right (cylIncl f) q)
    ((MapG.map (cylRetr f).op).app Y).right ((MapG.map (cylRetr f).op).app E).right (hf Y) (hf E)
    (mapG_nat_right (cylRetr f) q).symm (mapG_cylRetr_weak f hA Y hY)
    (mapG_cylRetr_weak f hA E hE)]

/-- **`J_p`-injective maps into level-Kan spectra.** -/
theorem rlp_genJp_iff_hc_of_levelKan (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B)
    (hB : IsLevelKan B) :
    (Jp p).rlp q ↔ (levelF q ∧ ∀ n, IsAdjSquareHC q n) ∧
      ∀ (n : ℕ) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}),
        IsMapSquareHC ((freeSpectrum n).map (dPoly s.1 s.2.1)) q := by
  rw [rlp_genJp_iff]
  constructor
  · rintro ⟨⟨hq, h1⟩, h2⟩
    refine ⟨⟨hq, fun n => (cornerMap_c_iff_of_levelKan q hq hB n).1 (h1 n)⟩, fun n s => ?_⟩
    exact (cornerMap_cylIncl_iff _ (free_cof_initial n _) (free_cof_initial n _) q hq hB).1
      (h2 n s)
  · rintro ⟨⟨hq, h1⟩, h2⟩
    refine ⟨⟨hq, fun n => (cornerMap_c_iff_of_levelKan q hq hB n).2 (h1 n)⟩, fun n s => ?_⟩
    exact (cornerMap_cylIncl_iff _ (free_cof_initial n _) (free_cof_initial n _) q hq hB).2
      (h2 n s)

end StableAdams.SectionedFibrationClassification.SymStab
