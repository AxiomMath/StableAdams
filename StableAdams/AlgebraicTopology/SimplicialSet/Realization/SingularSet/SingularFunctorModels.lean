module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.TopologicalSimplexModels
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Singular simplicial sets and realization in the coordinate model

The namespace `StableAdams.GammaSpaceHomotopyTheory.Models.CoordinateSimplex` contains `toSSet`,
`realization` and `sSetTopAdj`, adapted from `TopCat.toSSet`, `SSet.toTop` and `sSetTopAdj` in
`Mathlib/AlgebraicTopology/SingularSet.lean` at Mathlib `6c193806` (legacy, coordinate simplices).
The source bodies are `Presheaf.restrictedULiftYoneda.{0} SimplexCategory.toTop`,
`stdSimplex.leftKanExtension SimplexCategory.toTop` and `Presheaf.uliftYonedaAdjunction …`; the
same bodies are used here over the coordinate cosimplicial space `CoordinateSimplex.toTop`.

For any cosimplicial space `A`, write `sing A := Presheaf.restrictedULiftYoneda.{0} A`.

Main results:
* `CoordinateSimplex.toSSetIsoBaseline`, `CoordinateSimplex.realizationIsoBaseline`: the legacy
  singular functor and realization are isomorphic to Mathlib's, compatibly with the units of the
  two adjunctions (`CoordinateSimplex.sSetTopAdj_unit_baseline`);
* `kanComplex_of_iso`: Kan complexes are invariant under isomorphism;
* `mapπ₀_bijective_of_iso`: an isomorphism of simplicial sets induces a bijection on `π₀`.
-/

open CategoryTheory Simplicial Opposite

set_option autoImplicit false

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Models

open SSet

/-! ### Generic singular functors -/

/-- The singular functor of a cosimplicial space (`Presheaf.restrictedULiftYoneda.{0} A`). -/
noncomputable abbrev sing (A : SimplexCategory ⥤ TopCat.{u}) : TopCat.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} A

/-! ### The functors of the legacy model -/

namespace CoordinateSimplex

/-- Adapted from `TopCat.toSSet` (Mathlib `6c193806`, `Mathlib/AlgebraicTopology/SingularSet.lean`). -/
noncomputable def toSSet : TopCat.{u} ⥤ SSet.{u} :=
  Presheaf.restrictedULiftYoneda.{0} toTop.{u}

/-- Adapted from `SSet.toTop` (Mathlib `6c193806`, `Mathlib/AlgebraicTopology/SingularSet.lean`). -/
noncomputable def realization : SSet.{u} ⥤ TopCat.{u} :=
  SSet.stdSimplex.{u}.leftKanExtension toTop

set_option backward.isDefEq.respectTransparency false in
/-- Adapted from `sSetTopAdj` (Mathlib `6c193806`, `Mathlib/AlgebraicTopology/SingularSet.lean`). -/
noncomputable def sSetTopAdj : realization.{u} ⊣ toSSet.{u} :=
  Presheaf.restrictedULiftYonedaAdjunction.{0}
    (L := SSet.stdSimplex.{u}.leftKanExtension toTop)
    (SSet.stdSimplex.{u}.leftKanExtensionUnit toTop)

/-- The legacy singular functor is isomorphic to the baseline one, by precomposition with
`toTopIsoBaseline`. -/
noncomputable def toSSetIsoBaseline : toSSet.{u} ≅ TopCat.toSSet.{u} :=
  Functor.isoWhiskerLeft uliftYoneda.{0}
    ((Functor.whiskeringLeft _ _ _).mapIso (NatIso.op toTopIsoBaseline.{u}.symm))

/-- The legacy realization is isomorphic to the baseline one: the conjugate of
`toSSetIsoBaseline`. -/
noncomputable def realizationIsoBaseline : realization.{u} ≅ SSet.toTop.{u} :=
  ((conjugateIsoEquiv sSetTopAdj _root_.sSetTopAdj).symm toSSetIsoBaseline).symm

lemma sSetTopAdj_unit_baseline (K : SSet.{u}) :
    sSetTopAdj.unit.app K ≫ toSSetIsoBaseline.hom.app (realization.obj K) ≫
      TopCat.toSSet.map (realizationIsoBaseline.hom.app K) = _root_.sSetTopAdj.unit.app K := by
  rw [← Category.assoc,
    unit_conjugateEquiv_symm sSetTopAdj _root_.sSetTopAdj toSSetIsoBaseline.hom K,
    Category.assoc, ← Functor.map_comp]
  have : ((conjugateEquiv sSetTopAdj _root_.sSetTopAdj).symm toSSetIsoBaseline.hom).app K ≫
      realizationIsoBaseline.hom.app K = 𝟙 _ :=
    realizationIsoBaseline.inv_hom_id_app K
  rw [this]
  simp

end CoordinateSimplex

/-! ### Horn filling -/

/-- Kan complexes are invariant under isomorphism. -/
lemma kanComplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y) [KanComplex X] : KanComplex Y := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨φ, hφ⟩ := (horn.IsCompatible.of_hom (hf.desc ≫ e.inv)).exists_lift_of_kanComplex
  refine ⟨φ ≫ e.hom, fun j hj => ?_⟩
  rw [← Category.assoc, hφ j hj, Category.assoc, Category.assoc, e.inv_hom_id,
    Category.comp_id, hf.ι_desc]

/-! ### Components -/

lemma mapπ₀_bijective_of_iso {X Y : SSet.{u}} (e : X ≅ Y) : Function.Bijective (mapπ₀ e.hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨mapπ₀ e.inv, fun a => ?_, fun a => ?_⟩
  · rw [← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply]
  · rw [← mapπ₀_comp_apply, e.inv_hom_id, mapπ₀_id_apply]

end StableAdams.GammaSpaceHomotopyTheory.Models
