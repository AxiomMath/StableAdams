module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Projection
import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet

namespace StableAdams.PicardGammaSpace.InvertiblePresentation

noncomputable section
universe u

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  (hm : CoCart.IsSymMonPresentation p)

abbrev coreProjection := (RelativeCore.relativeCore p).ι ≫ p

include hm in
theorem core_left : leftFibrations (coreProjection p) := by
  let := hm.1.1
  exact RelativeCore.relativeCore_leftFibration p hm.1

include hm in
theorem core_monoidal : CoCart.IsSymMonPresentation (coreProjection p) :=
  RelativeCoreMonoidal.relativeCore_monoidal p hm

abbrev projection := InvertiblePicard.projection (coreProjection p)
  (core_left p hm) (core_monoidal p hm)

def inclusion : (RelativeCore.relativeCore
    (FullMonoidal.projection (coreProjection p)
      (InvertiblePicard.P (coreProjection p) (core_left p hm) (core_monoidal p hm))) : SSet.{u}) ⟶ E :=
  (RelativeCore.relativeCore
    (FullMonoidal.projection (coreProjection p)
      (InvertiblePicard.P (coreProjection p) (core_left p hm) (core_monoidal p hm)))).ι ≫
    (TermFam.full (InvertiblePicard.P (coreProjection p)
      (core_left p hm) (core_monoidal p hm))).ι ≫ (RelativeCore.relativeCore p).ι

theorem inclusion_over : inclusion p hm ≫ p = projection p hm := by
  simp only [inclusion, projection, InvertiblePicard.projection,
    FullMonoidal.picardProjection, FullMonoidal.projection, coreProjection, Category.assoc]

theorem properties :
    leftFibrations (projection p hm) ∧ CoCart.IsSymMonPresentation (projection p hm) :=
  InvertiblePicard.picard_properties (coreProjection p) (core_left p hm) (core_monoidal p hm)

def unitVertex (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    InvertibleComponents.vertex (coreProjection p) 1 := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (ComponentSegal.fibreIso (coreProjection p) 1).hom.app _
    ((RelativeCoreMonoidal.fiberIso p 1).inv.app _ (Core.cv x))

theorem unitVertex_val (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    (unitVertex p hm x).val.val = x.val := rfl

def IsInvertible (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) : Prop :=
  InvertibleComponents.IsInvertible (coreProjection p) (core_left p hm) (core_monoidal p hm)
    (unitVertex p hm x)

theorem actual_inverse_iff (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    letI := LeftFibTot.fib_kan (coreProjection p) (core_left p hm)
      (CommaRect.bv (CoCart.pt 1))
    IsInvertible p hm x ↔
      ∃ y z e : InvertibleComponents.vertex (coreProjection p) 1,
        InvertibleComponents.Tensor (coreProjection p) (core_left p hm) (unitVertex p hm x) y z ∧
        InvertibleComponents.Unit (coreProjection p) e ∧
        CTest.EqRel (CommaRect.Eb (coreProjection p) (CoCart.pt 1) : SSet.{u}) z e :=
  InvertibleComponents.isInvertible_iff_actual_inverse (coreProjection p)
    (core_left p hm) (core_monoidal p hm) (unitVertex p hm x)


include hm in
theorem unitVertex_surjective :
    Function.Surjective (unitVertex p hm) := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  intro y
  let y' := (ComponentSegal.fibreIso (coreProjection p) 1).inv.app _ y
  let z := (RelativeCoreMonoidal.fiberIso p 1).hom.app _ y'
  exact ⟨z.val, rfl⟩

theorem unitVertex_equivalence_iff
    (x y : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    letI := hm.1.1
    letI : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
      rw [KanFib.fib_eq]
      exact Span.fib_quasicategory p (CoCart.vtx 1)
    letI := LeftFibTot.fib_kan (coreProjection p) (core_left p hm)
      (CommaRect.bv (CoCart.pt 1))
    CTest.EqRel (CommaRect.Eb (coreProjection p) (CoCart.pt 1) : SSet.{u})
      (unitVertex p hm x) (unitVertex p hm y) ↔
      CTest.EqRel (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) x y := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  let := LeftFibTot.fib_kan (coreProjection p) (core_left p hm)
    (CommaRect.bv (CoCart.pt 1))
  let e := (ComponentSegal.fibreIso (coreProjection p) 1).symm ≪≫
    RelativeCoreMonoidal.fiberIso p 1
  constructor
  · intro h
    exact CTest.eqRel_map
      (e.hom ≫ (Core.core (CoCart.fib p (CoCart.vtx 1) : SSet.{u})).ι) h
  · intro h
    have hc := (CET.pi0_iff x y).mpr h
    exact (InvertibleComponents.kan_components_iff _ _).mp
      (congrArg (mapπ₀ e.inv) hc)

def Tensor (x y z : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) : Prop :=
  InvertibleComponents.Tensor (coreProjection p) (core_left p hm)
    (unitVertex p hm x) (unitVertex p hm y) (unitVertex p hm z)

def Unit (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) : Prop :=
  InvertibleComponents.Unit (coreProjection p) (unitVertex p hm x)

theorem actual_inverse_original_iff
    (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌) :
    letI := hm.1.1
    letI : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
      rw [KanFib.fib_eq]
      exact Span.fib_quasicategory p (CoCart.vtx 1)
    IsInvertible p hm x ↔
      ∃ y z e : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌,
        Tensor p hm x y z ∧ Unit p hm e ∧
        CTest.EqRel (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) z e := by
  let := hm.1.1
  let : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}).Quasicategory := by
    rw [KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  constructor
  · intro hx
    obtain ⟨y, z, e, ht, hu, he⟩ := (actual_inverse_iff p hm x).mp hx
    obtain ⟨y, rfl⟩ := unitVertex_surjective p hm y
    obtain ⟨z, rfl⟩ := unitVertex_surjective p hm z
    obtain ⟨e, rfl⟩ := unitVertex_surjective p hm e
    exact ⟨y, z, e, ht, hu, (unitVertex_equivalence_iff p hm z e).mp he⟩
  · rintro ⟨y, z, e, ht, hu, he⟩
    exact (actual_inverse_iff p hm x).mpr ⟨unitVertex p hm y, unitVertex p hm z,
      unitVertex p hm e, ht, hu, (unitVertex_equivalence_iff p hm z e).mpr he⟩

theorem tensor_invertible
    (x y z : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌)
    (h : Tensor p hm x y z) (hx : IsInvertible p hm x) (hy : IsInvertible p hm y) :
    IsInvertible p hm z :=
  InvertibleComponents.tensor_invertible (coreProjection p) (core_left p hm)
    (core_monoidal p hm) _ _ _ h hx hy

theorem unit_invertible (x : (CoCart.fib p (CoCart.vtx 1) : SSet.{u}) _⦋0⦌)
    (h : Unit p hm x) : IsInvertible p hm x :=
  InvertibleComponents.unit_invertible (coreProjection p) (core_left p hm)
    (core_monoidal p hm) _ h

end
end StableAdams.PicardGammaSpace.InvertiblePresentation
