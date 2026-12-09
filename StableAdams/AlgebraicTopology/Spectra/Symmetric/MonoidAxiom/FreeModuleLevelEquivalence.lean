module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.ModelStructure
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.DayProductLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashing with a free module preserves level weak maps of arbitrary spectra

For the relative smash product `∧ = ⊗_𝕊` of symmetric spectra (adapted from Tau Ceti, `SymmetricSpectrum =
Mod SymmetricSequence 𝕊`):

* **`whiskerRight_freeModule_levelW`**: for every symmetric sequence `G` and every level weak map
  `q : X ⟶ Y` between ARBITRARY spectra, `q ▷ 𝕊⊙G` is level weak.  The comparison
  `relFreeIso : X ∧_𝕊 (𝕊 ⊙ G) ≅ X ⊙ G` (`relFreeHom_natural`, `ev_rtModMap_id_right`) identifies
  its levels with the levels of the Day product `q ▷ G`, which are weak by `dayWhiskerRight_weak`.
* **`whiskerRight_free_levelW`**, `whiskerLeft_free_levelW`: in particular for the free spectra
  `F_a K = 𝕊 ⊙ seqFree a K`, on either side (braiding).
-/

open CategoryTheory MonoidalCategory Limits MorphismProperty Simplicial

set_option linter.style.haveILetI false

namespace StableAdams.SymmetricMonoidalLocalization.StableMonoid

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.RelSmash
  StableAdams.SectionedFibrationClassification.SymSp.ModLim StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

local notation "𝕊" => SymmetricSequence.sphere

/-- Level weak maps are invariant under isomorphisms of arrows. -/
lemma levelW_of_arrowIso {A B C D : SymmetricSpectrum} {f : A ⟶ B} {g : C ⟶ D}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk g) (hg : levelW g) : levelW f := fun n =>
  (mono_weak_of_arrowIso' (f := ((evSpectrum n).map f).right) (g := ((evSpectrum n).map g).right)
    ((evSpectrum n ⋙ CategoryTheory.Under.forget _).mapArrow.mapIso e)).2 (hg n)

/-- **Smashing with a free module preserves level weak maps of arbitrary spectra.** -/
theorem whiskerRight_freeModule_levelW {X Y : SymmetricSpectrum} (q : X ⟶ Y) (hq : levelW q)
    (G : SymmetricSequence.{0}) : levelW (q ▷ (freeModuleFunctor 𝕊).obj G) := by
  have hseq : ∀ x : FiniteBijection, SSetW.IsWeakEquivalence (q.hom.natTrans.app x).right := by
    rintro ⟨m⟩
    exact hq m
  have hrt : levelW (rtModMap 𝕊 q (𝟙 G)) := fun n => by
    change SSetW.IsWeakEquivalence ((evSpectrum n).map (rtModMap 𝕊 q (𝟙 G))).right
    rw [ev_rtModMap_id_right]
    exact dayWhiskerRight_weak q.hom hseq G _
  have e := relFreeHom_natural 𝕊 q (𝟙 G)
  rw [(freeModuleFunctor 𝕊).map_id, tensorHom_id] at e
  exact levelW_of_arrowIso (CategoryTheory.Arrow.isoMk (relFreeIso 𝕊 X G) (relFreeIso 𝕊 Y G) e.symm) hrt

/-- **Smashing with a free spectrum `F_a K` preserves level weak maps of arbitrary spectra.** -/
theorem whiskerRight_free_levelW {X Y : SymmetricSpectrum} (q : X ⟶ Y) (hq : levelW q) (a : ℕ)
    (K : PointedSSet.{0}) : levelW (q ▷ (freeSpectrum a).obj K) :=
  whiskerRight_freeModule_levelW q hq ((seqFree a).obj K)

/-- The left-hand version, by the braiding. -/
theorem whiskerLeft_free_levelW {X Y : SymmetricSpectrum} (q : X ⟶ Y) (hq : levelW q) (a : ℕ)
    (K : PointedSSet.{0}) : levelW ((freeSpectrum a).obj K ◁ q) :=
  levelW_of_arrowIso (CategoryTheory.Arrow.isoMk (β_ _ X) (β_ _ Y) (BraidedCategory.braiding_naturality_right ((freeSpectrum a).obj K) q).symm)
    (whiskerRight_free_levelW q hq a K)

end StableAdams.SymmetricMonoidalLocalization.StableMonoid
