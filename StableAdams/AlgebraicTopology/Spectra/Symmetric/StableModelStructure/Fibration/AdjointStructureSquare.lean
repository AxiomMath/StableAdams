module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.Forget
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial adjoint structure maps and their squares

* `Ωs = Map_*(C, -)`, the simplicial loop functor of pointed simplicial sets (internal hom of
  `PointedSSet`, `C` the circle `PointedSSet.circle`);
* `adjStruct E n : E_n ⟶ Ωs E_{n+1}`, adjoint to the first-coordinate structure map
  `C ∧ E_n ≅ C^{∧1} ∧ E_n → E_{n+1}` (the structure map of `U E = forgetSeq E`), natural in `E`;
* `IsAdjSquareHC q n`: the adjoint structure square of `q : E ⟶ B` in level `n`,
  ```
  E_n  ──→ Ωs E_{n+1}
   │            │
  B_n  ──→ Ωs B_{n+1}
  ```
  is homotopy cartesian in the derived sense (`StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact`, Kan–Quillen) on underlying simplicial sets.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

/-- The simplicial loop functor `Ωs = Map_*(C, -)`. -/
noncomputable abbrev Ωs : PointedSSet.{0} ⥤ PointedSSet.{0} := ihom PointedSSet.circle

/-- `C ≅ C^{∧1}`. -/
noncomputable abbrev t1 : PointedSSet.circle ⟶ Sph 1 := toSmashPowOne PointedSSet.circle

/-- The structure map, typed through the evaluation functors. -/
noncomputable abbrev sStr (E : SymmetricSpectrum) (n : ℕ) :
    Sph 1 ⊗ (evSpectrum n).obj E ⟶ (evSpectrum (n + 1)).obj E :=
  seqStructure E n

/-- The structure map in the circle coordinate, `C ∧ E_n → E_{n+1}`. -/
noncomputable def circStruct (E : SymmetricSpectrum) (n : ℕ) :
    PointedSSet.circle ⊗ (evSpectrum n).obj E ⟶ (evSpectrum (n + 1)).obj E :=
  t1 ▷ _ ≫ sStr E n

/-- The adjoint structure map `E_n → Ωs E_{n+1}`. -/
noncomputable def adjStruct (E : SymmetricSpectrum) (n : ℕ) :
    (evSpectrum n).obj E ⟶ Ωs.obj ((evSpectrum (n + 1)).obj E) :=
  curry (circStruct E n)

lemma circStruct_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') (n : ℕ) :
    circStruct E n ≫ (evSpectrum (n + 1)).map f =
      PointedSSet.circle ◁ (evSpectrum n).map f ≫ circStruct E' n := by
  have h : sStr E n ≫ (evSpectrum (n + 1)).map f = Sph 1 ◁ (evSpectrum n).map f ≫ sStr E' n :=
    seqStructure_natural f n
  rw [circStruct, circStruct, Category.assoc, h, ← Category.assoc, ← Category.assoc,
    whisker_exchange]

/-- Naturality of the adjoint structure maps. -/
theorem adjStruct_natural {E E' : SymmetricSpectrum} (f : E ⟶ E') (n : ℕ) :
    adjStruct E n ≫ Ωs.map ((evSpectrum (n + 1)).map f) =
      (evSpectrum n).map f ≫ adjStruct E' n := by
  rw [adjStruct, adjStruct, ← curry_natural_right (circStruct E n),
    ← curry_natural_left _ (circStruct E' n)]
  exact congrArg curry (circStruct_natural f n)

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- The adjoint structure square of `q` in level `n` is homotopy cartesian. -/
def IsAdjSquareHC {E B : SymmetricSpectrum} (q : E ⟶ B) (n : ℕ) : Prop :=
  StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact
    (Ωs.map ((evSpectrum (n + 1)).map q)).right (adjStruct B n).right (adjStruct E n).right
    ((evSpectrum n).map q).right
    (by rw [← Under.comp_right, ← Under.comp_right, adjStruct_natural])

end StableAdams.SectionedFibrationClassification.SymStab
