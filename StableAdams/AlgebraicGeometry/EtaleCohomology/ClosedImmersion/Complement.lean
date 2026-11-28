/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ClosedImmersion.OpenClosedSequence
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.NNReal.Defs

@[expose] public section

/-!
# Complementary open and closed immersions

Let `j : U ⟶ X` be an open immersion and `i : Z ⟶ X` a closed immersion with
`Set.range i = (Set.range j)ᶜ`.

* `isIso_residueFieldMap_of_isPreimmersion`: the residue field maps of a closed immersion (more
  generally a preimmersion) are isomorphisms;
* `exists_factor_of_mem_range`: a field-valued point of `X` whose image lies in the image of `i`
  factors through `i`;
* `isEmpty_pullback_of_compl` and `coversPoints_of_compl`: `U ×_X Z = ∅` and `CoversPoints j i` hold.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry GrothendieckTopology

namespace StableAdams.EtaleHomotopyType

namespace Constructible

/-- **Residue field maps of preimmersions are isomorphisms.** -/
instance isIso_residueFieldMap_of_isPreimmersion {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsPreimmersion i] (z : Z) : IsIso (i.residueFieldMap z) := by
  have hsurj : Function.Surjective (i.residueFieldMap z) := by
    intro a
    obtain ⟨b, rfl⟩ := Scheme.residue_surjective Z z a
    obtain ⟨c, rfl⟩ := i.stalkMap_surjective z b
    exact ⟨X.residue (i z) c, congrArg (fun φ => φ c)
      (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap i z))⟩
  have hinj : Function.Injective (i.residueFieldMap z) := (i.residueFieldMap z).hom.injective
  exact (ConcreteCategory.isIso_iff_bijective _).2 ⟨hinj, hsurj⟩

/-- **Field points landing in a closed subscheme factor through it.** -/
theorem exists_factor_of_mem_range {Z X : Scheme.{u}} (i : Z ⟶ X) [IsPreimmersion i]
    {Ω : Type u} [Field Ω] (xb : Spec (.of Ω) ⟶ X)
    (h : xb (default : PrimeSpectrum Ω) ∈ Set.range i) :
    ∃ zb : Spec (.of Ω) ⟶ Z, zb ≫ i = xb := by
  obtain ⟨⟨x, ψ⟩, hxb⟩ := (Scheme.SpecToEquivOfField Ω X).symm.surjective xb
  change Spec.map ψ ≫ X.fromSpecResidueField x = xb at hxb
  have hx : x = xb (default : PrimeSpectrum Ω) :=
    (Scheme.fromSpecResidueField_apply x _).symm.trans
      (congrArg (fun φ : Spec (.of Ω) ⟶ X => φ (default : PrimeSpectrum Ω)) hxb)
  obtain ⟨z, hz⟩ := h
  have hzx : i z = x := hz.trans hx.symm
  refine ⟨Spec.map ψ ≫ Spec.map (X.residueFieldCongr hzx).hom ≫
      Spec.map (inv (i.residueFieldMap z)) ≫ Z.fromSpecResidueField z, ?_⟩
  have e1 : Spec.map (inv (i.residueFieldMap z)) ≫ Z.fromSpecResidueField z ≫ i =
      X.fromSpecResidueField (i z) := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
      ← Spec.map_comp, IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have e2 : Spec.map (X.residueFieldCongr hzx).hom ≫ X.fromSpecResidueField (i z) =
      X.fromSpecResidueField x := Scheme.residueFieldCongr_fromSpecResidueField hzx
  simp only [Category.assoc]
  rw [e1, e2, hxb]

/-- Open/closed complementarity gives `U ×_X Z = ∅`. -/
theorem isEmpty_pullback_of_compl {U X Z : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X)
    (hc : Set.range i = (Set.range j)ᶜ) :
    IsEmpty ((Limits.pullback j i : Scheme.{u}) : Type u) := by
  refine ⟨fun t => ?_⟩
  have e : j (pullback.fst j i t) = i (pullback.snd j i t) :=
    congrArg (fun φ => φ t) (pullback.condition (f := j) (g := i))
  have h1 : i (pullback.snd j i t) ∈ (Set.range j)ᶜ := hc ▸ Set.mem_range_self _
  exact h1 ⟨_, e⟩

/-- **Every geometric point lies in `U` or in `Z`.** -/
theorem coversPoints_of_compl {U X Z : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
    [IsClosedImmersion i] (hc : Set.range i = (Set.range j)ᶜ) : CoversPoints j i := by
  intro Ω _ _ xb
  let p0 : Spec (.of Ω) := (default : PrimeSpectrum Ω)
  by_cases hj : xb p0 ∈ Set.range j
  · left
    have hr : Set.range xb ⊆ Set.range j := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim (α := PrimeSpectrum Ω) p p0]
      exact hj
    exact ⟨IsOpenImmersion.lift j xb hr, IsOpenImmersion.lift_fac _ _ _⟩
  · right
    have hi : xb p0 ∈ Set.range i := hc ▸ hj
    exact exists_factor_of_mem_range i xb hi

end Constructible

end StableAdams.EtaleHomotopyType
