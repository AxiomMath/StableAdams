module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Topology.Homotopy Simplicial

universe u
noncomputable section

namespace StableAdams.SuspensionSpectrumHomEquiv

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.LevelToStableHomotopyGroup

def componentHomotopy (E : Spectrum.{u}) :
    (PtSSet.toSSet.obj (E.E 0)).π₀ ≃
      HomotopyGroup (Fin 0) (|PtSSet.toSSet.obj (E.E 0)|) (E.rb 0) :=
  (piZeroRealizationEquiv _).symm.trans HomotopyGroup.pi0EquivZerothHomotopy.symm

def componentStable (E : Spectrum.{u}) (a : (PtSSet.toSSet.obj (E.E 0)).π₀) :
    E.stableHomotopyGroup 0 :=
  levelToOrdered E 0 0 (componentHomotopy E a)

def componentStableEquiv {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) :
    (PtSSet.toSSet.obj (E.E 0)).π₀ ≃ E.stableHomotopyGroup 0 :=
  (componentHomotopy E).trans (levelOrderedEquiv hE 0 0)

theorem componentStable_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) :
    Function.Bijective (componentStable E) :=
  (componentStableEquiv hE).bijective

def vertexStable (E : Spectrum.{u}) (x : (E.E 0).obj (op ⦋0⦌)) :
    E.stableHomotopyGroup 0 :=
  componentStable E (SSet.π₀.mk x)

theorem componentHomotopy_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (a : (PtSSet.toSSet.obj (E.E 0)).π₀) :
    componentHomotopy F (SSet.mapπ₀ (PtSSet.toSSet.map (f.f 0)) a) =
      StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.lev f 0 0 (componentHomotopy E a) := by
  apply HomotopyGroup.pi0EquivZerothHomotopy.injective
  simp only [componentHomotopy, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [piZeroRealizationEquiv_symm_naturality]
  induction a with
  | mk x => rfl

theorem componentStable_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (a : (PtSSet.toSSet.obj (E.E 0)).π₀) :
    stableHomotopyGroupMap f 0 (componentStable E a) =
      componentStable F (SSet.mapπ₀ (PtSSet.toSSet.map (f.f 0)) a) := by
  change stableHomotopyGroupMap f (orderedDegree 0 0) (levelToOrdered E 0 0 (componentHomotopy E a)) =
    levelToOrdered F 0 0 (componentHomotopy F (SSet.mapπ₀ _ a))
  exact (levelToOrdered_natural f 0 0 _).trans
    (congrArg (levelToOrdered F 0 0) (componentHomotopy_natural f a).symm)

theorem vertexStable_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (x : (E.E 0).obj (op ⦋0⦌)) :
    stableHomotopyGroupMap f 0 (vertexStable E x) = vertexStable F ((f.f 0).app _ x) :=
  componentStable_natural f (SSet.π₀.mk x)

end StableAdams.SuspensionSpectrumHomEquiv
