module

public import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.Defs
public import Mathlib.CategoryTheory.Limits.HasExactLimitsOfShape
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import TauCeti.AlgebraicTopology.Singular.Additivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology equivalences: two-out-of-three and coproducts

Generic tools for `IsHomologyEquiv R` (isomorphisms on singular homology with coefficients `R`
in every degree):

* isomorphisms of spaces are homology equivalences (`isHomologyEquiv_of_isIso`);
* two-out-of-three, and transfer along commutative squares whose vertical maps are homology
  equivalences (`isHomologyEquiv_iff_of_square`);
* disjoint unions of homology equivalences are homology equivalences (Tau Ceti additivity), when
  coproducts are exact in the coefficient category.
-/

open CategoryTheory Limits Topology

universe u v

namespace StableAdams.ArithmeticFractureSquare.CubeAttachment

variable {C : Type v} [Category.{u} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

section Basic

theorem isHomologyEquiv_of_isIso {X Y : TopCat.{u}} (f : X ⟶ Y) [IsIso f] :
    IsHomologyEquiv R f := fun n =>
  ⟨⟨SSet.homologyMap (TopCat.toSSet.map (inv f)) R n, by
      rw [← SSet.homologyMap_comp, ← Functor.map_comp, IsIso.hom_inv_id, CategoryTheory.Functor.map_id,
        SSet.homologyMap_id],
    by rw [← SSet.homologyMap_comp, ← Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
        SSet.homologyMap_id]⟩⟩

theorem IsHomologyEquiv.comp {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHomologyEquiv R f) (hg : IsHomologyEquiv R g) : IsHomologyEquiv R (f ≫ g) :=
  fun n => by
    have := hf n
    have := hg n
    rw [Functor.map_comp, SSet.homologyMap_comp]
    infer_instance

theorem IsHomologyEquiv.of_comp_left {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsHomologyEquiv R f) (hfg : IsHomologyEquiv R (f ≫ g)) : IsHomologyEquiv R g :=
  fun n => by
    have := hf n
    have h := hfg n
    rw [Functor.map_comp, SSet.homologyMap_comp] at h
    exact IsIso.of_isIso_comp_left (SSet.homologyMap (TopCat.toSSet.map f) R n) _

theorem IsHomologyEquiv.of_comp_right {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsHomologyEquiv R g) (hfg : IsHomologyEquiv R (f ≫ g)) : IsHomologyEquiv R f :=
  fun n => by
    have := hg n
    have h := hfg n
    rw [Functor.map_comp, SSet.homologyMap_comp] at h
    exact IsIso.of_isIso_comp_right _ (SSet.homologyMap (TopCat.toSSet.map g) R n)

/-- **Transfer along a square.** If `i ≫ g = g' ≫ i'` with `i` and `i'` homology equivalences,
then `g` is a homology equivalence iff `g'` is. -/
theorem isHomologyEquiv_iff_of_square {X Y X' Y' : TopCat.{u}} {i : X' ⟶ X} {i' : Y' ⟶ Y}
    {g : X ⟶ Y} {g' : X' ⟶ Y'} (w : i ≫ g = g' ≫ i') (hi : IsHomologyEquiv R i)
    (hi' : IsHomologyEquiv R i') : IsHomologyEquiv R g ↔ IsHomologyEquiv R g' := by
  constructor
  · intro hg
    exact hi'.of_comp_right R (w ▸ hi.comp R hg)
  · intro hg'
    exact hi.of_comp_left R (w.symm ▸ hg'.comp R hi')

end Basic

/-! ### Disjoint unions -/

section Coproducts

variable {ι : Type u} [HasExactColimitsOfShape (Discrete ι) C]

/-- The disjoint union `Σ i, X i ⟶ Σ i, Y i` of a family of maps. -/
def sigmaMap {X Y : ι → TopCat.{u}} (g : ∀ i, X i ⟶ Y i) :
    TopCat.of (Σ i, X i) ⟶ TopCat.of (Σ i, Y i) :=
  TopCat.ofHom ⟨Sigma.map id fun i => g i, continuous_sigma fun i =>
    continuous_sigmaMk.comp (g i).hom.continuous⟩

/-- **Additivity.** A disjoint union of homology equivalences is a homology equivalence. -/
theorem isHomologyEquiv_sigmaMap {X Y : ι → TopCat.{u}} (g : ∀ i, X i ⟶ Y i)
    (hg : ∀ i, IsHomologyEquiv R (g i)) : IsHomologyEquiv R (sigmaMap g) := by
  intro n
  let H := (AlgebraicTopology.singularHomologyFunctor C n).obj R
  have hX := TauCeti.isColimitCofanSingularHomology X C R n
  have hY := TauCeti.isColimitCofanSingularHomology Y C R n
  have hw : ∀ i, H.map (TopCat.sigmaι X i) ≫ H.map (sigmaMap g) =
      H.map (g i) ≫ H.map (TopCat.sigmaι Y i) := fun i => by
    rw [← H.map_comp, ← H.map_comp]
    rfl
  have hgi : ∀ i, IsIso (H.map (g i)) := fun i => hg i n
  let inv' : H.obj (TopCat.of (Σ i, Y i)) ⟶ H.obj (TopCat.of (Σ i, X i)) :=
    Cofan.IsColimit.desc hY fun i => inv (H.map (g i)) ≫ H.map (TopCat.sigmaι X i)
  have hfac : ∀ i, H.map (TopCat.sigmaι Y i) ≫ inv' =
      inv (H.map (g i)) ≫ H.map (TopCat.sigmaι X i) := fun i =>
    Cofan.IsColimit.fac hY _ i
  have e₁ : H.map (sigmaMap g) ≫ inv' = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext hX _ _ fun i => ?_
    change H.map (TopCat.sigmaι X i) ≫ H.map (sigmaMap g) ≫ inv' = H.map (TopCat.sigmaι X i) ≫ 𝟙 _
    rw [Category.comp_id]
    rw [← Category.assoc, hw, Category.assoc, hfac, IsIso.hom_inv_id_assoc]
  have e₂ : inv' ≫ H.map (sigmaMap g) = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext hY _ _ fun i => ?_
    change H.map (TopCat.sigmaι Y i) ≫ inv' ≫ H.map (sigmaMap g) = H.map (TopCat.sigmaι Y i) ≫ 𝟙 _
    rw [Category.comp_id]
    rw [← Category.assoc, hfac, Category.assoc, hw, IsIso.inv_hom_id_assoc]
  exact ⟨⟨inv', e₁, e₂⟩⟩

end Coproducts

end StableAdams.ArithmeticFractureSquare.CubeAttachment
