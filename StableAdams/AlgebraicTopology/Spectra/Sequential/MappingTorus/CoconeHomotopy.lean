module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtension
import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nonconstant homotopies on the actual closed mapping torus

A supplied full cylinder map determines a realized homotopy through its actual base leg.
The closed-loop image retains that homotopy followed by the original closing path.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.FreeSequentialSpectra
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

section Ordinary
universe v w
variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X, X)) (j : C(X, Y)) (H : j.Homotopy (j.comp f))

/-- Descent using the entire supplied homotopy from `j` to `j ∘ f`. -/
def descHomotopy : C(Torus f, Y) :=
  desc f j H.toContinuousMap H.apply_zero H.apply_one

/-- The loop formed by the homotopy track and the original mapped closing path. -/
def homotopyClosingLoop (x : X) (c : Path (f x) x) : Path (j x) (j x) :=
  (H.evalAt x).trans (c.map j.continuous)

/-- The full positive cylinder segment survives as the supplied homotopy track. -/
theorem descHomotopy_loop (x : X) (c : Path (f x) x) :
    (loop f x c).map (descHomotopy f j H).continuous =
      homotopyClosingLoop f j H x c := by
  apply Path.ext
  funext t
  change descHomotopy f j H ((loop f x c) t) =
    (homotopyClosingLoop f j H x c) t
  simp only [loop, homotopyClosingLoop, Path.trans_apply]
  split_ifs <;> rfl

end Ordinary

universe u
variable {R S : Spectrum.{u}} (f : R ⟶ R) (j : R ⟶ S)
  (e : parallelCylinder (𝟙 R) f ⟶ S)
  (hb : base (𝟙 R) f ≫ e = j)

include hb

/-- The realized full cylinder map takes the original vertex to its prescribed image. -/
theorem spectrumCocone_vertex (x : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    realizedSpectrumMap e (spectrumVertex f x) = realizedSpectrumMap j x := by
  have h := congrArg (fun m : R ⟶ S => toSSet.map (m.f 0)) hb
  change toSSet.map ((base (𝟙 R) f).f 0 ≫ e.f 0) = _ at h
  rw [Functor.map_comp] at h
  have hx := ConcreteCategory.congr_hom (congrArg SSet.toTop.map h) x
  rw [Functor.map_comp] at hx
  exact hx

/-- Realization of an actual cylinder cocone, retaining every interval parameter. -/
def spectrumCoconeHomotopy :
    (realizedSpectrumMap j).Homotopy
      ((realizedSpectrumMap j).comp (realizedEnd (toSSet.map (f.f 0)))) where
  toContinuousMap := (realizedSpectrumMap e).comp (spectrumCylinder f)
  map_zero_left x := by
    have h := spectrumCompare_cylinder f 0 x
    rw [cylinder_zero, spectrumCompare_vertex] at h
    exact (congrArg (realizedSpectrumMap e) h.symm).trans
      (spectrumCocone_vertex f j e hb x)
  map_one_left x := by
    have h := spectrumCompare_cylinder f 1 x
    rw [cylinder_one, spectrumCompare_vertex] at h
    exact (congrArg (realizedSpectrumMap e) h.symm).trans
      (spectrumCocone_vertex f j e hb _)

/-- The realized homotopy is the full actual spectral interval image, not an endpoint proxy. -/
theorem spectrumCoconeHomotopy_apply (t : unitInterval)
    (x : SSet.toTop.obj (toSSet.obj (R.E 0))) :
    spectrumCoconeHomotopy f j e hb (t, x) =
      realizedSpectrumMap e (spectrumCylinder f (t, x)) := rfl

/-- The realized cocone agrees with ordinary descent on the base and the whole interval. -/
theorem spectrumCocone_compare :
    (realizedSpectrumMap e).comp (spectrumCompare f) =
      descHomotopy (realizedEnd (toSSet.map (f.f 0))) (realizedSpectrumMap j)
        (spectrumCoconeHomotopy f j e hb) := by
  apply continuousMap_ext (realizedEnd (toSSet.map (f.f 0)))
  · intro x
    exact spectrumCocone_vertex f j e hb x
  · intro t x
    rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
