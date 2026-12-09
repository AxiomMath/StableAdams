module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.VerticalEdge
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice

namespace StableAdams.PicardGammaSpace.RelativeCore

universe u

variable {E B : SSet.{u}} (p : E ⟶ B)

def relativeCore : E.Subcomplex where
  obj U := {s | ∀ α : ⦋1⦌ ⟶ U.unop,
    IsCoCartesian p (SSet.yonedaEquiv.symm (E.map α.op s))}
  map {U V} θ s hs α := by
    have h := hs (α ≫ θ.unop)
    simpa only [op_comp, Functor.map_comp_apply, Quiver.Hom.op_unop] using h

variable [InnerFibration p] [B.Quasicategory] (b : B _⦋0⦌)

local instance : (ContrFiber.fib p b : SSet.{u}).Quasicategory :=
  Span.fib_quasicategory p b

theorem fiber_edge_iff (e : Δ[1] ⟶ (ContrFiber.fib p b : SSet.{u})) :
    IsCoCartesian p (e ≫ (ContrFiber.fib p b).ι) ↔
      QCat.IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv e)) := by
  constructor
  · exact VerticalCoCart.fiber_edge_equivalence p b e
  · intro he
    obtain ⟨g, α, β, h₁, h₂, h₃, h₄, h₅, h₆⟩ := MarkedRect.inverse_data e he
    apply CompFilt.isCoCartesian_of_inverse' p
      (e ≫ (ContrFiber.fib p b).ι) (g ≫ (ContrFiber.fib p b).ι)
      (α ≫ (ContrFiber.fib p b).ι) (β ≫ (ContrFiber.fib p b).ι)
    · rw [← Category.assoc, h₁]
    · rw [← Category.assoc, h₂]
    · rw [← Category.assoc, h₃]
      simp only [Category.assoc]
    · rw [← Category.assoc, h₄]
    · rw [← Category.assoc, h₅]
    · rw [← Category.assoc, h₆]
      simp only [Category.assoc]

theorem preimage_eq_core :
    (relativeCore p).preimage (ContrFiber.fib p b).ι =
      Core.core (ContrFiber.fib p b : SSet.{u}) := by
  ext U s
  change (∀ α : ⦋1⦌ ⟶ U.unop,
    IsCoCartesian p (SSet.yonedaEquiv.symm (E.map α.op s.1))) ↔
    ∀ α : ⦋1⦌ ⟶ U.unop,
      QCat.IsEquivEdge (SSet.Edge.mk' ((ContrFiber.fib p b : SSet.{u}).map α.op s))
  apply forall_congr'
  intro α
  let t := (ContrFiber.fib p b : SSet.{u}).map α.op s
  let e : Δ[1] ⟶ (ContrFiber.fib p b : SSet.{u}) := SSet.yonedaEquiv.symm t
  have he : e ≫ (ContrFiber.fib p b).ι = SSet.yonedaEquiv.symm (E.map α.op s.1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    have h : SSet.yonedaEquiv e = t := Equiv.apply_symm_apply _ _
    rw [h, Equiv.apply_symm_apply]
    rfl
  rw [← he]
  exact (fiber_edge_iff p b e).trans
    (QCat.isEquivEdge_congr (SSet.Edge.mk' (SSet.yonedaEquiv e)) (SSet.Edge.mk' t)
      (Equiv.apply_symm_apply _ _))

def fiberSwapIso :
    (ContrFiber.fib ((relativeCore p).ι ≫ p) b : SSet.{u}) ≅
      ((relativeCore p).preimage (ContrFiber.fib p b).ι : SSet.{u}) where
  hom :=
    { app U := ↾fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      naturality U V θ := by ext s; rfl }
  inv :=
    { app U := ↾fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      naturality U V θ := by ext s; rfl }
  hom_inv_id := by ext U s; rfl
  inv_hom_id := by ext U s; rfl

def fiberCoreIso :
    (ContrFiber.fib ((relativeCore p).ι ≫ p) b : SSet.{u}) ≅
      (Core.core (ContrFiber.fib p b : SSet.{u}) : SSet.{u}) :=
  fiberSwapIso p b ≪≫ Subcomplex.eqToIso (preimage_eq_core p b)

end StableAdams.PicardGammaSpace.RelativeCore
