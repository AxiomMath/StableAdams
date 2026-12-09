module

public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.LeftAdjoint
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false

/-- The simplicial homotopy on level zero uses the given cylinder classifier
at every simplex of the interval. -/
def placStrictCylinderPrism_zeroHomotopy {E F : Spectrum.{1}} (ψ : E ⟶ E)
    (k : parallelCylinder (𝟙 E) ψ ⟶ F) :
    SSet.Homotopy (PtSSet.toSSet.map (((base (𝟙 E) ψ) ≫ k).f 0))
      (PtSSet.toSSet.map ((ψ ≫ base (𝟙 E) ψ ≫ k).f 0)) := by
  let s : PtSSet.toSSet.obj (E.E 0) ⊗ interval ⟶ PtSSet.toSSet.obj ((Spectrum.tensor E interval).E 0) :=
    { app := fun _ => TypeCat.ofHom (fun p => PointedSmash.mk p.1 (some p.2))
      naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  apply StableAdams.EtaleHomotopyType.HoLim.mkHomotopy (s ≫ PtSSet.toSSet.map ((homotopy (𝟙 E) ψ ≫ k).f 0))
  · have h : tensorEndpoint E 0 ≫ (homotopy (𝟙 E) ψ ≫ k) = base (𝟙 E) ψ ≫ k := by
      rw [← Category.assoc, endpoint_zero, Category.id_comp]
    exact congrArg (fun m : E ⟶ F => PtSSet.toSSet.map (m.f 0)) h
  · have h : tensorEndpoint E 1 ≫ (homotopy (𝟙 E) ψ ≫ k) = ψ ≫ base (𝟙 E) ψ ≫ k := by
      rw [← Category.assoc, endpoint_one, Category.assoc]
    exact congrArg (fun m : E ⟶ F => PtSSet.toSSet.map (m.f 0)) h

end StableAdams.PLocalStableAdamsConjecture
