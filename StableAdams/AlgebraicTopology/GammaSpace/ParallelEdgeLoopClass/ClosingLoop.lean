module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofMap
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The invariant closing loop of a realized edge

Kitchloo, Theorem 5.11 and its proof.

For a Γ-endomorphism `m` and an `m`-invariant Γ-map `j`, the invariant closing loop of the realized
path of an edge `ε : m₁ b ⟶ b` is, pointwise, the realized loop of the edge `j₁ ε`.
-/

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PLocalStableAdamsConjecture StableAdams.EvenPicardSpectrum.MayRectification StableAdams.PicardFundamentalGroup

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev U := PtSSet.toSSet.{1}

theorem stableTrace_congr_pointwise (E : Spectrum.{1}) {x y : realizedZero E}
    (p : Path x x) (q : Path y y) (h : ∀ t, p t = q t) : stableTrace E p = stableTrace E q := by
  obtain rfl : x = y := by simpa using h 0
  exact congrArg (stableTrace E) (Path.ext (funext h))

theorem realizedEdge_apply_map {K L : SSet.{1}} (f : K ⟶ L) {a b : K _⦋0⦌} (e : K.Edge a b)
    (t : unitInterval) :
    (SSet.toTop.map f).hom (realizedEdge e t) = realizedEdge (e.map f) t := by
  have h := realizedEdge_map f e
  exact (congrArg (fun p : Path _ _ ↦ p t) h)

theorem realizedEdge_apply_congr {K : SSet.{1}} {a b a' b' : K _⦋0⦌} (e : K.Edge a b)
    (e' : K.Edge a' b') (h : e.edge = e'.edge) (t : unitInterval) :
    realizedEdge e t = realizedEdge e' t := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

variable {B C : GammaSpace.{1}} (m : B ⟶ B) (j : B ⟶ C)

end StableAdams.EvenPicardSpectrum.MayRectification
