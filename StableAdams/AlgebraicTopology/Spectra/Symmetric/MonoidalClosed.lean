module

public import StableAdams.CategoryTheory.Monoidal.Mod.InternalHom
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The closed symmetric monoidal category of symmetric spectra

Model: the symmetric spectra adapted from Tau Ceti,
`SymmetricSpectrum = Mod SymmetricSequence.{0} sphere`.

The generic relative tensor product (`RelSmash`) and module internal hom (`ModHom`) specialise to
symmetric spectra:

* `E ∧_𝕊 D := coequalizer ((E ⊙ 𝕊) ⊙ D ⇉ E ⊙ D)` (right action of `E` through the Day symmetry,
  left action of `D`), with unit the sphere (`Mod.regular`), braiding descended from the Day
  symmetry: `SymmetricCategory SymmetricSpectrum`.
* `F_𝕊(D, E) := equalizer ([D, E] ⇉ [𝕊 ⊙ D, E])` of Day internal homs:
  `MonoidalClosed SymmetricSpectrum`.
* tensors with pointed simplicial sets `E ⊗ K := E ∧_𝕊 F₀ K` and the mapping objects
  `Map(E, D) := F_𝕊(E, D)_0` (level zero of the mapping equalizer), with
  `E ⊗ - ⊣ Map(E, -)`.
-/

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory MonoidalClosed

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra RelSmash ModLim

local notation "𝕊" => SymmetricSequence.sphere

/-- The relative smash `E ∧_𝕊 D` is the coequalizer of `(E ⊙ 𝕊) ⊙ D ⇉ E ⊙ D`. -/
lemma spSmash_X (E D : SymmetricSpectrum) :
    (E ⊗ D).X = coequalizer (((β_ E.X 𝕊).hom ≫ sm 𝕊 E.X) ▷ D.X)
      ((α_ E.X 𝕊 D.X).hom ≫ E.X ◁ sm 𝕊 D.X) := rfl

/-- The unit of the smash product is the sphere. -/
lemma spSmash_unit : (𝟙_ SymmetricSpectrum).X = 𝕊 := rfl

/-- The mapping spectrum is the equalizer of the Day internal homs `[D, E] ⇉ [𝕊 ⊙ D, E]`. -/
lemma spIhom_X (D E : SymmetricSpectrum) :
    ((ihom D).obj E).X = equalizer (preAct 𝕊 D E) (postAct 𝕊 D E) := rfl

lemma preAct_eq (D E : SymmetricSpectrum) :
    preAct 𝕊 D E = (pre (sm 𝕊 D.X)).app E.X := rfl

lemma postAct_eq (D E : SymmetricSpectrum) :
    postAct 𝕊 D E = curry ((α_ 𝕊 D.X _).hom ≫ 𝕊 ◁ (ihom.ev D.X).app E.X ≫ sm 𝕊 E.X) := rfl

/-- The tensor of a symmetric spectrum with a pointed simplicial set: `E ⊗ K := E ∧_𝕊 F₀ K`. -/
noncomputable def spTensorK (E : SymmetricSpectrum) : PointedSSet.{0} ⥤ SymmetricSpectrum :=
  freeSpectrum 0 ⋙ tensorLeft E

/-- The pointed mapping simplicial set `Map(E, D) := F_𝕊(E, D)_0`. -/
noncomputable def spMap (E : SymmetricSpectrum) : SymmetricSpectrum ⥤ PointedSSet.{0} :=
  ihom E ⋙ evSpectrum 0

/-- `E ⊗ - ⊣ Map(E, -)`. -/
noncomputable def spTensorMapAdj (E : SymmetricSpectrum) : spTensorK E ⊣ spMap E :=
  (freeSpectrumAdj 0).comp (ihom.adjunction E)

lemma spMap_obj (E D : SymmetricSpectrum) :
    (spMap E).obj D =
      (equalizer (preAct 𝕊 E D) (postAct 𝕊 E D)).functor.obj (FiniteBijection.mk 0) := rfl

end StableAdams.SectionedFibrationClassification.SymSp
