module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Colimits of sequential spectra are detected levelwise, and `U` preserves colimits

* **`isColimitOfLevels`**: a cocone of retained sequential spectra all of whose levels are colimit cocones is a
  colimit cocone (the structure maps descend by the colimit property of `Σ ∧ (-)`, which preserves
  colimits);
* **`forgetSeq_preservesColimitsOfShape`**: the actual forgetful functor `U = forgetSeq` from symmetric to
  sequential spectra preserves colimits of every small shape (levelwise it is `evSpectrum n`
  followed by the equivalence `toSimplicialPointed`).
-/

open CategoryTheory Limits

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqFilt

open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

variable {J : Type} [SmallCategory J] {F : J ⥤ Spectrum.{0}} (c : Cocone F)
  (h : ∀ k, IsColimit ((Spectrum.level k).mapCocone c))

/-- The levelwise descended maps. -/
noncomputable def levelDesc (s : Cocone F) (k : ℕ) : c.pt.E k ⟶ s.pt.E k :=
  (h k).desc ((Spectrum.level k).mapCocone s)

lemma ι_levelDesc (s : Cocone F) (j : J) (k : ℕ) : (c.ι.app j).f k ≫ levelDesc c h s k = (s.ι.app j).f k :=
  (h k).fac _ j

/-- **Levelwise colimit cocones of sequential spectra are colimit cocones.** -/
noncomputable def isColimitOfLevels : IsColimit c where
  desc s :=
    { f := levelDesc c h s
      comm := fun k => by
        have hs : IsColimit ((PtSSet.smashLeft ptCircle).mapCocone ((Spectrum.level k).mapCocone c)) :=
          isColimitOfPreserves _ (h k)
        refine hs.hom_ext fun j => ?_
        change PtSSet.smashMap (𝟙 ptCircle) ((c.ι.app j).f k) ≫ c.pt.σ k ≫ levelDesc c h s (k + 1) =
          PtSSet.smashMap (𝟙 ptCircle) ((c.ι.app j).f k) ≫
            PtSSet.smashMap (𝟙 ptCircle) (levelDesc c h s k) ≫ s.pt.σ k
        have e1 : PtSSet.smashMap (𝟙 ptCircle) ((c.ι.app j).f k) ≫ c.pt.σ k ≫ levelDesc c h s (k + 1) =
            (F.obj j).σ k ≫ (s.ι.app j).f (k + 1) :=
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ levelDesc c h s (k + 1))
            ((c.ι.app j).comm k).symm)).trans ((Category.assoc _ _ _).trans
              (congrArg ((F.obj j).σ k ≫ ·) (ι_levelDesc c h s j (k + 1))))
        have e2 := (s.ι.app j).comm k
        have e3 : PtSSet.smashMap (𝟙 ptCircle) ((c.ι.app j).f k) ≫
            PtSSet.smashMap (𝟙 ptCircle) (levelDesc c h s k) ≫ s.pt.σ k =
              PtSSet.smashMap (𝟙 ptCircle) ((s.ι.app j).f k) ≫ s.pt.σ k := by
          rw [← Category.assoc, Spectrum.smashMap_id_comp, ι_levelDesc]
        exact e1.trans (e2.trans e3.symm) }
  fac s j := Spectrum.hom_ext fun k => ι_levelDesc c h s j k
  uniq s m hm := Spectrum.hom_ext fun k =>
    (h k).uniq ((Spectrum.level k).mapCocone s) (m.f k) fun j =>
      congrArg (fun g => Spectrum.Hom.f g k) (hm j)

instance toSimplicialPointed_preservesColimits :
    PreservesColimitsOfSize.{0, 0} PointedSSet.toSimplicialPointed.{0} := by
  rw [← PointedSSet.simplicialPointedEquivalence_functor]
  infer_instance

/-- **`U = forgetSeq` preserves colimits of every small shape.** -/
instance forgetSeq_preservesColimitsOfShape : PreservesColimitsOfShape J forgetSeq where
  preservesColimit := ⟨fun hc => ⟨isColimitOfLevels _ fun k =>
    (isColimitOfPreserves (evSpectrum k ⋙ PointedSSet.toSimplicialPointed) hc : _)⟩⟩

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqFilt
