module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.EquivalenceComposite
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseTriangleFactorization
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice StableAdams.PicardGammaSpace

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

/-- **A vertex over arity one in the unit component is an actual unit mark**: it carries a
`q`-coCartesian lift over `fromZero` from an arity-zero vertex (`InvertibleComponents.Unit`). -/
theorem unit_of_component_one {E : SSet.{u}} (q : E ⟶ CoCart.NFin.{u}) (hp : leftFibrations q)
    (hm : CoCart.IsSymMonPresentation q) (v : InvertibleComponents.vertex q 1)
    (hv : letI := InvertibleComponents.componentMonoid q hp hm; π₀.mk v = 1) :
    InvertibleComponents.Unit q v := by
  letI := InvertibleComponents.componentMonoid q hp hm
  obtain ⟨u₀, z, hz⟩ := InvertibleComponents.unit_exists q hp hm
  have hu₀ := InvertibleComponents.unit_component q hp hm u₀ ⟨z, hz⟩
  obtain ⟨e₀, he₀B, he₀s, he₀t, he₀C⟩ := hz
  letI : InnerFibration q := hm.1.1
  have : E.Quasicategory := quasicategory_of_innerFibration q
  have : KanComplex (CommaRect.Eb q (CoCart.pt 1) : SSet.{u}) :=
    LeftFibTot.fib_kan q hp (CommaRect.bv (CoCart.pt 1))
  obtain ⟨b, hb⟩ := (InvertibleComponents.kan_components_iff u₀ v).1 (hu₀.trans hv.symm)
  let ι₀ := (CommaRect.Eb q (CoCart.pt 0)).ι
  let ι₁ := (CommaRect.Eb q (CoCart.pt 1)).ι
  have hsrc : E.δ 1 (SSet.yonedaEquiv e₀) = ι₀.app _ z := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ye_symm_face, he₀s, SSet.yonedaEquiv_symm_comp]
  have htgt : E.δ 0 (SSet.yonedaEquiv e₀) = ι₁.app _ u₀ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [ye_symm_face, he₀t, SSet.yonedaEquiv_symm_comp]
  let a : E.Edge (ι₀.app _ z) (ι₁.app _ u₀) := SSet.Edge.mk (SSet.yonedaEquiv e₀) hsrc htgt
  have ha : IsCoCartesian q (SSet.yonedaEquiv.symm a.edge) := by
    change IsCoCartesian q (SSet.yonedaEquiv.symm (SSet.yonedaEquiv e₀))
    rw [Equiv.symm_apply_apply]
    exact he₀C
  have haf : q.app _ a.edge =
      ComposableArrows.mk₁ (InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))) :=
    (SSet.yonedaEquiv_comp e₀ q).symm.trans
      ((congrArg SSet.yonedaEquiv he₀B).trans (Equiv.apply_symm_apply _ _))
  have hbv : q.app _ (b.map ι₁).edge = ComposableArrows.mk₁ (𝟙 (CoCart.pt.{u} 1)) := by
    have h := congrArg (fun φ => φ.app (op ⦋1⦌) b.edge)
      (ContrFiber.fib_ι_q q (CommaRect.bv (CoCart.pt.{u} 1)))
    exact h.trans (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  obtain ⟨e, heB, heC⟩ := exists_coCart_comp_equiv q
    (InvertibleComponents.baseMap (StableAdams.GammaSpaceHomotopyTheory.FinPt.fromZero (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))) a ha haf
    (b.map ι₁) (isEquivEdge_map ι₁ hb) hbv
  refine ⟨z, SSet.yonedaEquiv.symm e.edge, ?_, ?_, ?_, heC⟩
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact heB
  · rw [← ye_symm_face, Equiv.apply_symm_apply, e.src_eq, SSet.yonedaEquiv_symm_comp]
  · rw [← ye_symm_face, Equiv.apply_symm_apply, e.tgt_eq, SSet.yonedaEquiv_symm_comp]

end StableAdams.PicardFundamentalGroup
