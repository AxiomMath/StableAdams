module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DayConvolutionClosed
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.InjectiveFibration
public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.FreeModuleLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.DayProductLevelMono
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Limits Simplicial

namespace StableAdams.DayProductLevelMono

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.SymSp.RelSmash StableAdams.SectionedFibrationClassification.SymSp.ModLim
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SymmetricMonoidalLocalization.StableMonoid

local notation "𝕊" => SymmetricSequence.sphere

theorem levelMono_of_arrowIso {A B C D : SymmetricSpectrum} {f : A ⟶ B} {g : C ⟶ D}
    (e : Arrow.mk f ≅ Arrow.mk g) (hg : levelMono g) : levelMono f := fun n =>
  (mono_weak_of_arrowIso' (f := ((evSpectrum n).map f).right)
      (g := ((evSpectrum n).map g).right)
    ((evSpectrum n ⋙ Under.forget _).mapArrow.mapIso e)).1 (hg n)

theorem whiskerRight_freeModule_levelMono {X Y : SymmetricSpectrum}
    (q : X ⟶ Y) (hq : levelMono q) (G : SymmetricSequence.{0}) :
    levelMono (q ▷ (freeModuleFunctor 𝕊).obj G) := by
  have hseq : ∀ x : FiniteBijection, Mono (q.hom.natTrans.app x).right := by
    rintro ⟨m⟩
    exact hq m
  have hrt : levelMono (rtModMap 𝕊 q (𝟙 G)) := fun n => by
    change Mono ((evSpectrum n).map (rtModMap 𝕊 q (𝟙 G))).right
    rw [ev_rtModMap_id_right]
    exact dayWhiskerRight_mono q.hom hseq G _
  have e := relFreeHom_natural 𝕊 q (𝟙 G)
  rw [(freeModuleFunctor 𝕊).map_id, tensorHom_id] at e
  exact levelMono_of_arrowIso
    (Arrow.isoMk (relFreeIso 𝕊 X G) (relFreeIso 𝕊 Y G) e.symm) hrt

theorem whiskerRight_free_levelMono {X Y : SymmetricSpectrum}
    (q : X ⟶ Y) (hq : levelMono q) (a : ℕ) (K : PointedSSet.{0}) :
    levelMono (q ▷ (freeSpectrum a).obj K) :=
  whiskerRight_freeModule_levelMono q hq ((seqFree a).obj K)

theorem whiskerLeft_free_levelMono {X Y : SymmetricSpectrum}
    (q : X ⟶ Y) (hq : levelMono q) (a : ℕ) (K : PointedSSet.{0}) :
    levelMono ((freeSpectrum a).obj K ◁ q) :=
  levelMono_of_arrowIso
    (Arrow.isoMk (β_ _ X) (β_ _ Y)
      (BraidedCategory.braiding_naturality_right ((freeSpectrum a).obj K) q).symm)
    (whiskerRight_free_levelMono q hq a K)

theorem whiskerLeft_free_levelTrivMono {X Y : SymmetricSpectrum}
    (q : X ⟶ Y) (hq : levelTrivMono q) (a : ℕ) (K : PointedSSet.{0}) :
    levelTrivMono ((freeSpectrum a).obj K ◁ q) :=
  ⟨whiskerLeft_free_levelMono q hq.1 a K, whiskerLeft_free_levelW q hq.2 a K⟩

end StableAdams.DayProductLevelMono
