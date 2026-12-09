module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.UnitEndomorphisms.BaseMaps
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit edge of the actual presentation

For the actual presentation `p : E → N(Fin_*)` (`CoCart.IsSymMonPresentation p`) and an explicit
witness `hU : InvertibleComponents.Unit (qP p hm) uU` (an actual `qP`-coCartesian edge
`z → uU` over `⟨0⟩ → ⟨1⟩` in the Picard core):

* `fibQn`: every fibre `F_⟨n⟩` of `p` is a quasicategory;
* **`unit_edge`**: the image of the witnessing edge in `E` (through the actual inclusion
  `InvertiblePresentation.inclusion`) is a `p`-coCartesian edge over `⟨0⟩ → ⟨1⟩` from a vertex over
  `⟨0⟩` to the vertex of `uU` (it lies in the relative core of `p`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace

section Picard

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

include hm in
/-- The quasicategory structure of every fibre `F_⟨n⟩`. -/
theorem fibQn (n : ℕ) : (CoCart.fib p (CoCart.vtx n) : SSet.{u}).Quasicategory := by
  let := hm.1.1
  rw [KanFib.fib_eq]
  exact Span.fib_quasicategory p (CoCart.vtx n)

/-- **The actual unit edge in `E`.** -/
theorem unit_edge {uU : InvertibleComponents.vertex (qP p hm) 1}
    (hU : InvertibleComponents.Unit (qP p hm) uU) :
    ∃ (z₀ : E _⦋0⦌) (εu : E.Edge z₀ ((InvertiblePresentation.inclusion p hm).app _
        ((CommaRect.Eb (qP p hm) (CoCart.pt 1)).ι.app _ uU))),
      p.app _ z₀ = CoCart.vtx 0 ∧ p.app _ εu.edge = bE (zeroM 0 1) ∧
        IsCoCartesian p (SSet.yonedaEquiv.symm εu.edge) := by
  obtain ⟨z0, e, heB, he0, he1, heC⟩ := hU
  let ι := InvertiblePresentation.inclusion p hm
  have hpe : p.app _ (SSet.yonedaEquiv (e ≫ ι)) = bE (zeroM 0 1) := by
    rw [← ye_comp_app, Category.assoc, InvertiblePresentation.inclusion_over]
    change SSet.yonedaEquiv (e ≫ qP p hm) = _
    rw [heB, Equiv.apply_symm_apply]
    exact congrArg (fun f => ComposableArrows.mk₁ (AsSmall.up.map f : CoCart.pt.{u} 0 ⟶ CoCart.pt 1))
      (zero_from _)
  have hsrc : E.δ 1 (SSet.yonedaEquiv (e ≫ ι)) =
      ι.app _ ((CommaRect.Eb (qP p hm) (CoCart.pt 0)).ι.app _ z0) := by
    rw [Core.face_of_map, ← Category.assoc, he0, ye_comp_app, ye_comp_app, Equiv.apply_symm_apply]
  have htgt : E.δ 0 (SSet.yonedaEquiv (e ≫ ι)) =
      ι.app _ ((CommaRect.Eb (qP p hm) (CoCart.pt 1)).ι.app _ uU) := by
    rw [Core.face_of_map, ← Category.assoc, he1, ye_comp_app, ye_comp_app, Equiv.apply_symm_apply]
  refine ⟨_, SSet.Edge.mk (SSet.yonedaEquiv (e ≫ ι)) hsrc htgt, ?_, hpe, ?_⟩
  · rw [← hsrc, ← map_δ, hpe, bE_δ1]
  · -- the underlying edge lies in the relative core of `p`
    have hs := ((TermFam.full (InvertiblePicard.P (InvertiblePresentation.coreProjection p)
        (InvertiblePresentation.core_left p hm) (InvertiblePresentation.core_monoidal p hm))).ι.app _
      ((RelativeCore.relativeCore (FullMonoidal.projection (InvertiblePresentation.coreProjection p)
        (InvertiblePicard.P (InvertiblePresentation.coreProjection p) (InvertiblePresentation.core_left p hm)
          (InvertiblePresentation.core_monoidal p hm)))).ι.app _ (SSet.yonedaEquiv e))).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hs
    change IsCoCartesian p (SSet.yonedaEquiv.symm (ι.app _ (SSet.yonedaEquiv e)))
    exact hs

variable [(InvertibleFiberCore.presentationFibre p).Quasicategory]

end Picard

end StableAdams.PicardFundamentalGroup
