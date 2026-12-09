module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.HomologyVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of `ConstCoh` classes to small simplices

* `chainMap_comp_apply`: functoriality of simplicial chains;
* `singSubIso_comp_ι`: for `U ⊆ T`, the identification `singSubIso U` of `Sing U` with the
  subcomplex of `{U}`-small simplices of `Sing T`, followed by the inclusion, is `Sing` of the
  inclusion of `U`;
* `Hmap_smallSub_eq_zero`: a class of `ConstCoh.H k (Sing T)` whose restriction to `U` vanishes
  also vanishes on the subcomplex of `{U}`-small simplices.
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

universe u

variable {k : Type u} [Field k]

lemma chainMap_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (x : (Ch k X).X n) :
    ((SSet.chainComplexMap (f ≫ g) (ModuleCat.of k k)).f n).hom x =
      ((SSet.chainComplexMap g (ModuleCat.of k k)).f n).hom
        (((SSet.chainComplexMap f (ModuleCat.of k k)).f n).hom x) := by
  apply toFin_injective k Z n
  rw [toFin_map, toFin_map, toFin_map, ← Finsupp.mapDomain_comp]
  rfl

variable {K : SSet.{u}}

section top

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SmallSimplices

variable {T : TopCat.{0}}

lemma singSubIso_comp_ι (U : Set T) :
    (singSubIso U).hom ≫ (smallSub ({U} : Set (Set T))).ι = TopCat.toSSet.map (inclU U) := rfl

variable {k : Type} [Field k]

/-- Restriction to the small subcomplex vanishes when restriction to the open set does. -/
lemma Hmap_smallSub_eq_zero (U : Set T) {m : ℕ} (c : ConstCoh.H k (TopCat.toSSet.obj T) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU U)) m c = 0) :
    ConstCoh.Hmap k (smallSub ({U} : Set (Set T))).ι m c = 0 := by
  apply (ConstCoh.Hmap_bijective_of_isIso k (singSubIso U).hom m).1
  rw [map_zero, ← ConstCoh.Hmap_comp_apply, singSubIso_comp_ι]
  exact hc

end top

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
