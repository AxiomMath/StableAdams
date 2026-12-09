module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.UnitVertex
public import StableAdams.AlgebraicTopology.Picard.UnitComponent.StableLoopCoordinate
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.LoopHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The even-level trace equality from the projected (Picard-level) one

Kitchloo, Theorem 5.11 and its proof. `htrace_of_projected` compares, in the even Picard spectrum,
the stable trace of a loop `w` with the trace of the marked loop `s` at `y`.
The Picard projection `evenProjection` is injective on stable `π₁` (`evenProjection_positive`),
and `hs` identifies the projection of `s` with the pushed core loop `σ`. Hence the even-level
equality follows from the projected equality, which is the form produced by the right-leg trace
(`originalMayF4ApexLoop_projectedFoldTrace`) and the fold-to-unit-loop bridge.

The loop `w` on the even side is arbitrary; in the application it is the right-leg image of the apex loop.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.SectionedFibrationClassification StableAdams.PicardFundamentalGroup StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.Spectrum

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

variable {p : ℕ} [Fact p.Prime]

/-- Loops with equal homotopy classes have equal stable traces. -/
theorem stableTrace_eq_of_class (F : Spectrum.{1}) {a : SSet.toTop.obj (PtSSet.toSSet.obj (F.E 0))}
    (u v : Path a a) (h : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u) :
      FundamentalGroup _ a) = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk v)) :
    stableTrace F u = stableTrace F v :=
  stableTrace_eq_of_loopHomotopic F (Quotient.exact (congrArg CategoryTheory.End.asHom h))

/-- The positive loop path represents the edge loop. -/
theorem edgeLoop_eq_mk {Y : SSet.{1}} (x : Y _⦋0⦌) (s : (Core.LMap x x) _⦋0⦌) :
    edgeLoop x s = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (positiveLoopPath x s)) := rfl

/-- Stable traces of positive loops related by a vertex cast of their classes agree. -/
theorem stableTrace_positive_of_vertexCast (F : Spectrum.{1})
    {a b : (PtSSet.toSSet.obj (F.E 0)) _⦋0⦌} (h : a = b)
    (s : (Core.LMap a a) _⦋0⦌) (t : (Core.LMap b b) _⦋0⦌)
    (hc : vertexCast h (edgeLoop a s) = edgeLoop b t) :
    stableTrace F (positiveLoopPath a s) = stableTrace F (positiveLoopPath b t) := by
  subst h
  rw [vertexCast_rfl] at hc
  exact stableTrace_eq_of_class F _ _ hc

/-- The stable trace of the image of a positive loop is that of the pushed loop. -/
theorem stableTrace_map_positive {E F : Spectrum.{1}} (f : E ⟶ F)
    (y : (PtSSet.toSSet.obj (E.E 0)) _⦋0⦌) (s : (Core.LMap y y) _⦋0⦌) :
    stableHomotopyGroupMap f 1 (stableTrace E (positiveLoopPath y s)) =
      stableTrace F (positiveLoopPath ((PtSSet.toSSet.map (f.f 0)).app _ y)
        (pushLoop (PtSSet.toSSet.map (f.f 0)) y s)) := by
  rw [stableTrace_map]
  have hn := edgeLoop_natural (PtSSet.toSSet.map (f.f 0)) y s
  rw [FundamentalGroup.mapOfEq_apply, edgeLoop_eq_mk, edgeLoop_eq_mk,
    ← Path.Homotopic.Quotient.mk_map] at hn
  have key : ∀ {a b : SSet.toTop.obj (PtSSet.toSSet.obj (F.E 0))} (hab : a = b) (P : Path a a)
      (q : Path b b), (Path.Homotopic.Quotient.mk P).cast hab.symm hab.symm =
        Path.Homotopic.Quotient.mk q → stableTrace F P = stableTrace F q := by
    intro a b hab P q h
    subst hab
    exact stableTrace_eq_of_class F _ _ (congrArg FundamentalGroup.fromPath h)
  exact key (vertex_app (PtSSet.toSSet.map (f.f 0)) y) _ _ (congrArg CategoryTheory.End.asHom hn)

/-- **`htrace` from the projected trace equality.** For any `y, h, s, σ` with `hs` and any loop
`w` in the even zero space, the Picard-level equality implies the even-level one. -/
theorem htrace_of_projected (y : (targetZero p) _⦋0⦌)
    (h : (StableAdams.EvenPicardSpectrum.projectionZero p).app _ y =
      (coreToZero p).app _ (unitCoreVertex (mayUnitVertex p)))
    (s : (Core.LMap y y) _⦋0⦌)
    (σ : (Core.LMap (unitCoreVertex (mayUnitVertex p)) (unitCoreVertex (mayUnitVertex p))) _⦋0⦌)
    (hs : vertexCast h (edgeLoop _ (pushLoop (StableAdams.EvenPicardSpectrum.projectionZero p) y s)) =
      edgeLoop _ (pushLoop (coreToZero p) (unitCoreVertex (mayUnitVertex p)) σ))
    {x : SSet.toTop.obj (targetZero p)} (w : Path x x)
    (hproj : stableHomotopyGroupMap (evenPicardToPicard p) 1 (stableTrace (evenPicardSpectrum p) w) =
      stableTrace (picardSpectrum p)
        (positiveLoopPath _ (pushLoop (coreToZero p) (unitCoreVertex (mayUnitVertex p)) σ))) :
    stableTrace (evenPicardSpectrum p) w = stableTrace (evenPicardSpectrum p) (positiveLoopPath y s) := by
  apply (StableAdams.EvenPicardSpectrum.evenProjection_positive p 1 le_rfl).1
  change stableHomotopyGroupMap (evenPicardToPicard p) 1 _ = stableHomotopyGroupMap (evenPicardToPicard p) 1 _
  rw [hproj, stableTrace_map_positive]
  exact (stableTrace_positive_of_vertexCast (picardSpectrum p) h _ _ hs).symm

end StableAdams.PLocalStableAdamsConjecture
