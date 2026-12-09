module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.SpectrumParallelSquare
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.PicardFundamentalGroup StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.EvenPicardSpectrum.MayRectification

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.GammaBinary

private abbrev edgeClass {K : SSet.{1}} {x y : K _⦋0⦌} (e : K.Edge x y) :
    FundamentalGroupoid.mk (vertex x) ⟶ FundamentalGroupoid.mk (vertex y) :=
  ⟦realizedEdge e⟧

private theorem edgeComp_realized_class {K : SSet.{1}} {x y z : K _⦋0⦌}
    {e : K.Edge x y} {f : K.Edge y z} {d : K.Edge x z}
    (T : SSet.Edge.CompStruct e f d) : edgeClass e ≫ edgeClass f = edgeClass d := by
  let τ := T.simplex
  have hx : simplex τ (vtx 0) = vertex x := by
    have h := vtx_face T.simplex 2 0
    rw [T.d₂] at h
    exact h.symm.trans (edge_vtx₀ _ e.src_eq)
  have hy : simplex τ (vtx 1) = vertex y := by
    have h := vtx_face T.simplex 2 1
    rw [T.d₂] at h
    exact h.symm.trans (edge_vtx₁ _ e.tgt_eq)
  have hz : simplex τ (vtx 2) = vertex z := by
    have h := vtx_face T.simplex 0 1
    rw [T.d₀] at h
    exact h.symm.trans (edge_vtx₁ _ f.tgt_eq)
  have he : realizedEdge e = (ePath (simplex τ) 0 1).cast hx.symm hy.symm := by
    apply Path.ext
    funext s
    change ePath (simplex e.edge) 0 1 s = _
    rw [← T.d₂]
    exact congrFun (ePath_face₂ τ) s
  have hf : realizedEdge f = (ePath (simplex τ) 1 2).cast hy.symm hz.symm := by
    apply Path.ext
    funext s
    change ePath (simplex f.edge) 0 1 s = _
    rw [← T.d₀]
    exact congrFun (ePath_face₀ τ) s
  have hd : realizedEdge d = (ePath (simplex τ) 0 2).cast hx.symm hz.symm := by
    apply Path.ext
    funext s
    change ePath (simplex d.edge) 0 1 s = _
    rw [← T.d₁]
    exact congrFun (ePath_face₁ τ) s
  have ht : (realizedEdge d).Homotopic ((realizedEdge e).trans (realizedEdge f)) := by
    simpa only [← hd, ← he, ← hf] using triangle_homotopic τ hx hy hz
  exact (Quotient.sound ht).symm

section

variable (B : GammaSpace.{1})

private abbrev K := PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))

theorem gammaCutTrace_normalizedRectangles {x y x' y' : (K B) _⦋0⦌}
    (e₀ e₁ : (K B).Edge x y) (f₀ f₁ : (K B).Edge x' y')
    (r : (K B).Edge x x') (s : (K B).Edge y y')
    (d₀ d₁ : (K B).Edge x y')
    (a₀ : SSet.Edge.CompStruct e₀ s d₀) (b₀ : SSet.Edge.CompStruct r f₀ d₀)
    (a₁ : SSet.Edge.CompStruct e₁ s d₁) (b₁ : SSet.Edge.CompStruct r f₁ d₁) :
    gammaCutTrace B e₀ e₁ = gammaCutTrace B f₀ f₁ := by
  let j := PtSSet.toSSet.map B.nablaZeroIso.inv
  exact stableCutTrace_parallelSquares B.nabla
    (e₀.map j) (e₁.map j) (f₀.map j) (f₁.map j) (r.map j) (s.map j)
    ((edgeComp_realized_class (a₀.map j)).trans (edgeComp_realized_class (b₀.map j)).symm)
    ((edgeComp_realized_class (a₁.map j)).trans (edgeComp_realized_class (b₁.map j)).symm)

end

end StableAdams.PLocalStableAdamsConjecture.GammaBinary
