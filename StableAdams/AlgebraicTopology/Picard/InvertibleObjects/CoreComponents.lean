module

public import StableAdams.AlgebraicTopology.Picard.InvertibleObjects.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.FullSubcomplex
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Core
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.SectionedFibrationClassification SSet

namespace StableAdams.PicardGammaSpace.InvertibleCoreComponents

noncomputable section
universe u
variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u})
  (hp : leftFibrations p) (hm : CoCart.IsSymMonPresentation p)

abbrev fibre := (CommaRect.Eb p (CoCart.pt 1) : SSet.{u})

abbrev full := TermFam.full (InvertibleComponents.IsInvertible p hp hm)
def core : SSet.{u} := by
  let := LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  exact (StableAdams.SectionedFibrationClassification.Core.core (full p hp hm : SSet.{u}) : SSet.{u})

def inclusion : core p hp hm ⟶ fibre p := by
  let := LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  exact (StableAdams.SectionedFibrationClassification.Core.core (full p hp hm : SSet.{u})).ι ≫ (full p hp hm).ι

theorem component_isUnit (a : (core p hp hm).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    IsUnit (mapπ₀ (inclusion p hp hm) a) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  exact (TermFam.mem_full_zero_iff x.val.val).mp x.val.property

def componentUnit (a : (core p hp hm).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    (fibre p).π₀ˣ := by
  let := InvertibleComponents.componentMonoid p hp hm
  exact (component_isUnit p hp hm a).unit

theorem componentUnit_val (a : (core p hp hm).π₀) :
    letI := InvertibleComponents.componentMonoid p hp hm
    (componentUnit p hp hm a).val = mapπ₀ (inclusion p hp hm) a := by
  let := InvertibleComponents.componentMonoid p hp hm
  exact (component_isUnit p hp hm a).unit_spec

theorem inclusion_components_injective :
    Function.Injective (mapπ₀ (inclusion p hp hm)) := by
  let := LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  intro a b h
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := π₀.mk_surjective b
  have he : CTest.EqRel (fibre p) x.val.val y.val.val :=
    (InvertibleComponents.kan_components_iff _ _).mp h
  have hf : CTest.EqRel (full p hp hm : SSet.{u}) x.val y.val :=
    CTest.eqRel_full (FullCore.isFull_full _) x.val y.val he
  have hc := (StableAdams.SectionedFibrationClassification.Core.core_π₀_iff x.val y.val).mpr
    ((FullCore.eqRel_iff_iso x.val y.val).mp hf)
  exact hc

theorem componentUnit_bijective :
    letI := InvertibleComponents.componentMonoid p hp hm
    Function.Bijective (componentUnit p hp hm) := by
  let := LeftFibTot.fib_kan p hp (CommaRect.bv (CoCart.pt 1))
  let := InvertibleComponents.componentMonoid p hp hm
  constructor
  · intro a b h
    apply inclusion_components_injective p hp hm
    exact (componentUnit_val p hp hm a).symm.trans
      ((congrArg Units.val h).trans (componentUnit_val p hp hm b))
  · intro a
    obtain ⟨x, hx, ha⟩ := InvertibleComponents.every_unit_represented p hp hm a
    let z : (full p hp hm : SSet.{u}) _⦋0⦌ :=
      ⟨x, (TermFam.mem_full_zero_iff x).mpr hx⟩
    refine ⟨π₀.mk (StableAdams.SectionedFibrationClassification.Core.cv z), ?_⟩
    apply Units.ext
    exact (componentUnit_val p hp hm _).trans
      ((InvertibleComponents.componentUnit_val p hp hm x hx).symm.trans
        (congrArg Units.val ha))

def componentEquiv :
    letI := InvertibleComponents.componentMonoid p hp hm
    (core p hp hm).π₀ ≃ (fibre p).π₀ˣ := by
  let := InvertibleComponents.componentMonoid p hp hm
  exact Equiv.ofBijective _ (componentUnit_bijective p hp hm)

end
end StableAdams.PicardGammaSpace.InvertibleCoreComponents
