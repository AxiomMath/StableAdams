module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Presentation
public import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet QCat

namespace StableAdams.PicardGammaSpace.InvertibleFiberCore

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  (hm : CoCart.IsSymMonPresentation p)

abbrev q := InvertiblePresentation.coreProjection p
abbrev hq := InvertiblePresentation.core_left p hm
abbrev hmq := InvertiblePresentation.core_monoidal p hm
abbrev presentationFibre := (CoCart.fib p (CoCart.vtx 1) : SSet.{u})
abbrev invertibleFull := TermFam.full (InvertiblePresentation.IsInvertible p hm)

def invertibleCore : SSet.{u} := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (Core.core (invertibleFull p hm : SSet.{u}) : SSet.{u})

def ambientCore : SSet.{u} := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (Core.core (presentationFibre p) : SSet.{u})

def fibreCoreIso :
    (CommaRect.Eb (q p) (CoCart.pt 1) : SSet.{u}) ≅
      ambientCore p hm := by
  let := hm.1.1
  exact (ComponentSegal.fibreIso (q p) 1).symm ≪≫ RelativeCoreMonoidal.fiberIso p 1

def toPresentationFibre : (CommaRect.Eb (q p) (CoCart.pt 1) : SSet.{u}) ⟶ presentationFibre p := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (fibreCoreIso p hm).hom ≫ (Core.core (presentationFibre p)).ι

def fullToInvertibleFull :
    (InvertibleCoreComponents.full (q p) (hq p hm) (hmq p hm) : SSet.{u}) ⟶
      (invertibleFull p hm : SSet.{u}) :=
  FullRestriction.fullMap (toPresentationFibre p hm) _ _ fun _x hx => hx

def invertibleCoreToFull :
    invertibleCore p hm ⟶
      (InvertibleCoreComponents.full (q p) (hq p hm) (hmq p hm) : SSet.{u}) := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact FullRestriction.liftFull
    (Core.coreMap (invertibleFull p hm).ι ≫ (fibreCoreIso p hm).inv)
    (InvertibleComponents.IsInvertible (q p) (hq p hm) (hmq p hm))
    fun x => (TermFam.mem_full_zero_iff x.val.val).mp x.val.property

def coreIso :
    InvertibleCoreComponents.core (q p) (hq p hm) (hmq p hm) ≅ invertibleCore p hm := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  let := LeftFibTot.fib_kan (q p) (hq p hm) (CommaRect.bv (CoCart.pt 1))
  let : KanComplex (invertibleCore p hm) :=
    Core.core_kanComplex (X := (invertibleFull p hm : SSet.{u}))
  exact
    { hom := Core.coreMap (fullToInvertibleFull p hm)
      inv := Core.kanToCore (invertibleCoreToFull p hm)
      hom_inv_id := by ext U x; rfl
      inv_hom_id := by ext U x; rfl }

def unitFibreIso :
    (CoCart.fib (InvertiblePresentation.projection p hm) (CoCart.vtx 1) : SSet.{u}) ≅
      invertibleCore p hm :=
  InvertiblePicard.unitIso (q p) (hq p hm) (hmq p hm) ≪≫ coreIso p hm

def originalInclusion : invertibleCore p hm ⟶ E := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (Core.core (invertibleFull p hm : SSet.{u})).ι ≫ (invertibleFull p hm).ι ≫
    (CoCart.fib p (CoCart.vtx 1)).ι

theorem unitFibreIso_inclusion :
    (unitFibreIso p hm).hom ≫ originalInclusion p hm =
      (CoCart.fib (InvertiblePresentation.projection p hm) (CoCart.vtx 1)).ι ≫
        InvertiblePresentation.inclusion p hm := by
  ext U x
  rfl

theorem original_components
    (x y : (invertibleFull p hm : SSet.{u}) _⦋0⦌) :
    letI := hm.1.1
    letI : (presentationFibre p).Quasicategory := by
      rw [presentationFibre, KanFib.fib_eq]
      exact Span.fib_quasicategory p (CoCart.vtx 1)
    π₀.mk (Core.cv x) = π₀.mk (Core.cv y) ↔
      CTest.EqRel (presentationFibre p) x.val y.val := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact (FullCore.core_components_iff (FullCore.isFull_full _) x y).trans
    (FullCore.eqRel_iff_iso x.val y.val).symm

theorem original_predicate_saturated
    (x y : (presentationFibre p) _⦋0⦌) :
    letI := hm.1.1
    letI : (presentationFibre p).Quasicategory := by
      rw [presentationFibre, KanFib.fib_eq]
      exact Span.fib_quasicategory p (CoCart.vtx 1)
    CTest.EqRel (presentationFibre p) x y →
      InvertiblePresentation.IsInvertible p hm x →
      InvertiblePresentation.IsInvertible p hm y := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  intro h hx
  exact InvertibleComponents.invertible_of_equivalence (q p) (hq p hm) (hmq p hm) _ _
    ((InvertiblePresentation.unitVertex_equivalence_iff p hm x y).mpr h) hx

theorem invertibleCore_kan : KanComplex (invertibleCore p hm) := by
  let := hm.1.1
  let : (presentationFibre p).Quasicategory := by
    rw [presentationFibre, KanFib.fib_eq]
    exact Span.fib_quasicategory p (CoCart.vtx 1)
  exact Core.core_kanComplex (X := (invertibleFull p hm : SSet.{u}))


end
end StableAdams.PicardGammaSpace.InvertibleFiberCore
