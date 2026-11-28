module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FamilyConjugation
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass
open StableAdams.PicardFundamentalGroup StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.SectionedFibrationClassification
open StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private theorem map_pathClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a : X} {b : Y} (h : f a = b) (q : Path a a) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath ⟦q⟧) =
      FundamentalGroup.fromPath ⟦(q.map f.continuous).cast h.symm h.symm⟧ := by
  rw [FundamentalGroup.mapOfEq_apply]
  change FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.cast (Path.Homotopic.Quotient.mk (q.map f.continuous)) _ _) = _
  rw [← Path.Homotopic.Quotient.mk_cast]
  rfl

theorem positiveEdgeCut_image_class {K L : SSet.{1}} {a b : K _⦋0⦌}
    (e₀ e₁ : K.Edge a b) (s : (Core.LMap b b) _⦋0⦌)
    (hs : edgeLoop b s = FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧)
    (f : K ⟶ L) :
    edgeLoop _ (pushLoop f b s) =
      FundamentalGroup.fromPath ⟦positiveEdgeCut (e₀.map f) (e₁.map f)⟧ := by
  refine (edgeLoop_natural f b s).symm.trans ?_
  rw [hs, map_pathClass, positiveEdgeCut_map]

theorem stableCutTrace_family (E : Spectrum.{1}) {K : SSet.{1}} [SSet.KanComplex K]
    (G : K ⊗ (Δ[1] : SSet.{1}) ⟶ PtSSet.toSSet.obj (E.E 0))
    (f₀ f₁ : K ⟶ PtSSet.toSSet.obj (E.E 0))
    (h₀ : CoCart.vI K 0 ≫ G = f₀) (h₁ : CoCart.vI K 1 ≫ G = f₁)
    {a b : K _⦋0⦌} (e₀ e₁ : K.Edge a b) :
    stableTrace E (positiveEdgeCut (e₀.map f₀) (e₁.map f₀)) =
      stableTrace E (positiveEdgeCut (e₀.map f₁) (e₁.map f₁)) := by
  obtain ⟨s, hs⟩ := exists_edgeLoop_eq b (FundamentalGroup.fromPath ⟦positiveEdgeCut e₀ e₁⟧)
  have hsrc : simplex (vEdge G b) (vtx 0) = vertex (f₀.app _ b) :=
    (vEdge_simplex_vtx G b 0).trans (congrArg (fun f : K ⟶ _ ↦ vertex (f.app _ b)) h₀)
  have htgt : simplex (vEdge G b) (vtx 1) = vertex (f₁.app _ b) :=
    (vEdge_simplex_vtx G b 1).trans (congrArg (fun f : K ⟶ _ ↦ vertex (f.app _ b)) h₁)
  apply stableTrace_conjugateClass E (edgePath (vEdge G b) hsrc htgt)
  rw [← positiveEdgeCut_image_class e₀ e₁ s hs f₀, ← positiveEdgeCut_image_class e₀ e₁ s hs f₁]
  exact (edgeLoop_family_conj' G b f₀ f₁ h₀ h₁ hsrc htgt s).symm

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
