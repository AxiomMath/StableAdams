module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.ComponentTransport
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.KanFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.ComponentTransport

noncomputable section
universe u
variable {B : Type u} [SmallCategory B] {E : SSet.{u}}
variable (p : E ⟶ nerve B) (hp : leftFibrations p)

theorem exists_transport_vertex {b c : B} (f : b ⟶ c)
    (x : (CommaRect.Eb p b : SSet.{u}) _⦋0⦌) :
    ∃ (y : (CommaRect.Eb p c : SSet.{u}) _⦋0⦌) (e : Δ[1] ⟶ E),
      e ≫ p = SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f) ∧
      stdSimplex.δ 1 ≫ e = SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p b).ι ∧
      stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p c).ι ∧
      PrefixSlice.IsCoCartesian p e ∧ map p hp f (π₀.mk x) = π₀.mk y := by
  let base : Δ[1] ⟶ nerve B :=
    SSet.yonedaEquiv.symm (show (nerve B) _⦋1⦌ from ComposableArrows.mk₁ f)
  have h0 : (SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p b).ι) ≫ p =
      stdSimplex.δ 1 ≫ base := by
    rw [Category.assoc, ContrFiber.fib_ι_q, SSet.comp_const]
    apply SSet.yonedaEquiv.injective
    simp only [base, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]
    exact (LeftFibTot.n1_δ1 f).symm
  obtain ⟨e, he0, heB, heC⟩ :=
    (CoCart.leftFibration_isCoCartesianFibration p hp).1.2 base
      (SSet.yonedaEquiv.symm x ≫ (CommaRect.Eb p b).ι) h0
  have hyB : (stdSimplex.δ 0 ≫ e) ≫ p = SSet.const (CommaRect.bv c) := by
    rw [Category.assoc, heB]
    apply SSet.yonedaEquiv.injective
    simp only [base, stdSimplex.δ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply]
    exact LeftFibTot.n1_δ0 f
  let yMap := ContrFiber.fibLift p (CommaRect.bv c) (stdSimplex.δ 0 ≫ e) hyB
  let y := SSet.yonedaEquiv yMap
  have hy : stdSimplex.δ 0 ≫ e = SSet.yonedaEquiv.symm y ≫ (CommaRect.Eb p c).ι := by
    rw [show SSet.yonedaEquiv.symm y = yMap from SSet.yonedaEquiv.symm_apply_apply yMap]
    exact (ContrFiber.fibLift_ι _ _ _ _).symm
  exact ⟨y, e, heB, he0, hy, heC, map_mk_of_edge p hp f e heB x y he0 hy⟩

end
end StableAdams.PicardGammaSpace.ComponentTransport
