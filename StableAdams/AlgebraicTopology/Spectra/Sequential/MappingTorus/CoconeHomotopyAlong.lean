module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.CoconeHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.EquivariantMap
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full homotopies along equivariant level-zero inclusions

The original forward inclusion pulls back the whole realized homotopy.
Descent and the positive closed-loop image preserve its interval direction.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory Topology StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.FreeSequentialSpectra StableAdams.MappingTorusLoopClass
open scoped unitInterval Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

section Ordinary
universe v w z
variable {X : Type v} {Y : Type w} {Z : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (a : C(X, X)) (f : C(Y, Y)) (i : C(X, Y))
  (hi : ∀ x, i (a x) = f (i x)) (j : C(Y, Z)) (H : j.Homotopy (j.comp f))

/-- Pullback of the entire homotopy along the supplied forward equivariant map. -/
def homotopyAlong : (j.comp i).Homotopy ((j.comp i).comp a) :=
  (H.compContinuousMap i).cast rfl
    (ContinuousMap.ext fun x => congrArg j (hi x).symm)

/-- Pullback retains every original time parameter. -/
theorem homotopyAlong_apply (t : unitInterval) (x : X) :
    homotopyAlong a f i hi j H (t, x) = H (t, i x) := rfl

/-- Descent commutes with the actual equivariant torus map on its whole interval. -/
theorem descHomotopy_map :
    (descHomotopy f j H).comp (map a f i hi) =
      descHomotopy a (j.comp i) (homotopyAlong a f i hi j H) := by
  apply continuousMap_ext a <;> intros <;> rfl

end Ordinary

universe u
variable {R S : Spectrum.{u}} (f : R ⟶ R) (j : R ⟶ S)
  (e : parallelCylinder (𝟙 R) f ⟶ S) (hb : base (𝟙 R) f ≫ e = j)
  {L : SSet.{u}} (a : L ⟶ L) (i : L ⟶ toSSet.obj (R.E 0))
  (hi : a ≫ i = i ≫ toSSet.map (f.f 0))

/-- The actual spectral cocone homotopy pulled back to the original simplicial source. -/
def spectrumCoconeHomotopyAlong :
    ((realizedSpectrumMap j).comp (SSet.toTop.map i).hom).Homotopy
      (((realizedSpectrumMap j).comp (SSet.toTop.map i).hom).comp (realizedEnd a)) :=
  homotopyAlong (realizedEnd a) (realizedEnd (toSSet.map (f.f 0)))
    (SSet.toTop.map i).hom (realized_intertwines f i hi)
    (realizedSpectrumMap j) (spectrumCoconeHomotopy f j e hb)

/-- The full original spectral interval is retained after the actual inclusion. -/
theorem spectrumCoconeHomotopyAlong_apply (t : unitInterval) (x : SSet.toTop.obj L) :
    spectrumCoconeHomotopyAlong f j e hb a i hi (t, x) =
      realizedSpectrumMap e (spectrumCylinder f (t, SSet.toTop.map i x)) := rfl

/-- The original simplicial torus descends through the complete actual cocone. -/
theorem spectrumCocone_compareAlong :
    (realizedSpectrumMap e).comp (spectrumCompareAlong f i hi) =
      descHomotopy (realizedEnd a) ((realizedSpectrumMap j).comp (SSet.toTop.map i).hom)
        (spectrumCoconeHomotopyAlong f j e hb a i hi) := by
  rw [spectrumCompareAlong, ← ContinuousMap.comp_assoc, spectrumCocone_compare]
  exact descHomotopy_map _ _ _ _ _ _

include hb

/-- The exact image vertex is the original forward inclusion followed by the base map. -/
theorem spectrumCocone_compareAlong_vertex (x : SSet.toTop.obj L) :
    realizedSpectrumMap e (spectrumCompareAlong f i hi (vertex (realizedEnd a) x)) =
      realizedSpectrumMap j (SSet.toTop.map i x) :=
  ContinuousMap.congr_fun (spectrumCocone_compareAlong f j e hb a i hi)
    (vertex (realizedEnd a) x)

/-- The exact closed-loop image retains the pulled-back full track and closing path. -/
theorem spectrumCocone_loopAlong (x : SSet.toTop.obj L) (c : Path (realizedEnd a x) x) :
    (((loop (realizedEnd a) x c).map (spectrumCompareAlong f i hi).continuous).map
      (realizedSpectrumMap e).continuous).cast
        (spectrumCocone_compareAlong_vertex f j e hb a i hi x).symm
        (spectrumCocone_compareAlong_vertex f j e hb a i hi x).symm =
      homotopyClosingLoop (realizedEnd a)
        ((realizedSpectrumMap j).comp (SSet.toTop.map i).hom)
        (spectrumCoconeHomotopyAlong f j e hb a i hi) x c := by
  have he :
      (((loop (realizedEnd a) x c).map (spectrumCompareAlong f i hi).continuous).map
        (realizedSpectrumMap e).continuous).cast
          (spectrumCocone_compareAlong_vertex f j e hb a i hi x).symm
          (spectrumCocone_compareAlong_vertex f j e hb a i hi x).symm =
      (loop (realizedEnd a) x c).map
        (descHomotopy (realizedEnd a) ((realizedSpectrumMap j).comp (SSet.toTop.map i).hom)
          (spectrumCoconeHomotopyAlong f j e hb a i hi)).continuous := by
    apply Path.ext
    funext t
    exact ContinuousMap.congr_fun (spectrumCocone_compareAlong f j e hb a i hi) _
  rw [he]
  exact descHomotopy_loop _ _ _ x c

/-- The ordered trace of the original source keeps the full nonconstant pulled-back image. -/
theorem spectrumCocone_stableTraceAlong
    (x : SSet.toTop.obj L) (c : Path (realizedEnd a x) x) :
    stableHomotopyGroupMap e 1 (stableTrace (parallelCylinder (𝟙 R) f)
      ((loop (realizedEnd a) x c).map (spectrumCompareAlong f i hi).continuous)) =
      stableTrace S (homotopyClosingLoop (realizedEnd a)
        ((realizedSpectrumMap j).comp (SSet.toTop.map i).hom)
        (spectrumCoconeHomotopyAlong f j e hb a i hi) x c) := by
  refine (stableTrace_map e _).trans (stableTrace_ext S _ _ ?_)
  intro t
  exact congrArg (fun q => q t) (spectrumCocone_loopAlong f j e hb a i hi x c)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
