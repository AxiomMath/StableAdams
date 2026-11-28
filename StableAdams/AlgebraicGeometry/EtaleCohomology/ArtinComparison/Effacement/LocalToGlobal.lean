module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local-to-global assembly of killing

A class is killable as soon as every scheme
point, or for a scheme locally of finite type over `Spec ℂ` every closed point, has an étale neighbourhood on which
the pulled-back class is killable.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {p : ℕ} [Fact p.Prime]

/-- Killing a class at every scheme point by an étale neighbourhood kills it. -/
theorem killable_of_local (Z : Over SpecC) {m : ℕ}
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) (m + 1))
    (h : ∀ z : Z.left, ∃ (U : Over SpecC) (u : U ⟶ Z), Etale u.left ∧ z ∈ Set.range u.left ∧
      Killable p U (m + 1) (Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map u)) (m + 1) c)) :
    Killable p Z (m + 1) c := by
  choose U u he hz hK using h
  exact killable_of_cover Z U u he (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z, hz z⟩) c hK

/-- A scheme locally of finite type over `Spec ℂ` is Jacobson. -/
instance jacobsonSpace_of_lft (Z : Over SpecC) [LocallyOfFiniteType Z.hom] : JacobsonSpace Z.left :=
  LocallyOfFiniteType.jacobsonSpace Z.hom

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
