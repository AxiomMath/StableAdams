module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SingularSet
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

theorem homologyMap_scalar_of_homotopy_comparison
    (R : Type u) [CommRing R] (k : ℕ) (s : ℤ)
    {A B : TopCat.{u}} (f : A ⟶ A) (g : B ⟶ B) (e : A ⟶ B)
    (he : IsIso (SSet.homologyMap (TopCat.toSSet.map e) (ModuleCat.of R R) k))
    (h : (f ≫ e).hom.Homotopy (e ≫ g).hom)
    (hs : SSet.homologyMap (TopCat.toSSet.map f) (ModuleCat.of R R) k = s • 𝟙 _) :
    SSet.homologyMap (TopCat.toSSet.map g) (ModuleCat.of R R) k = s • 𝟙 _ := by
  letI := he
  have square := SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet h) (ModuleCat.of R R) k
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    SSet.homologyMap_comp, SSet.homologyMap_comp] at square
  apply (cancel_epi (SSet.homologyMap (TopCat.toSSet.map e) (ModuleCat.of R R) k)).1
  rw [← square, hs, Preadditive.zsmul_comp, Category.id_comp,
    Preadditive.comp_zsmul, Category.comp_id]

end StableAdams.RankOneFiberDegree
