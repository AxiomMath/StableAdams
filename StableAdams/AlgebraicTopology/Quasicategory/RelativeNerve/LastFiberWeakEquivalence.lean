module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LastFiberContraction
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak clauses of the relative-nerve terminal contraction

* The last-fiber inclusion `Z(⊤) → R_P Z` is a simplicial homotopy equivalence, hence a Kan–Quillen
  weak equivalence (no Kan condition).
* An objectwise weak natural map `φ : Y ⟶ Y'` of diagrams `B ⥤ sSet` induces a simplexwise weak map
  (`W_sx`) of relative nerves: over a simplex `τ : Δ[r] → N B`, with `τ = N F'` after
  `Δ[r] ≅ N[r]`, the pullback is `R_{[r]}(F'^* Y)` and the last fibers commute with `φ`; two-out-of-three.
* Objectwise functorial Kan replacement `Y → Y^f` (the anodyne/Kan-fibration factorization of
  `Y(b) → ∗`) is objectwise weak with Kan values, so it is a `W_sx` map into the coCartesian relative
  nerve `R_B Y^f`; if `Y(b)` is a point, `Y^f(b)` is weakly contractible with that point retained.
-/

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RelNerve

open StableAdams.GammaSpaceHomotopyTheory SimpWeak KanFib

lemma endIncl_zero (X : SSet.{u}) : endIncl X 0 = ι₀ := rfl

lemma endIncl_one (X : SSet.{u}) : endIncl X 1 = ι₁ := rfl

section Top

variable {P : Type u} [Preorder P] [OrderTop P] (Z : P ⥤ SSet.{u})

/-- **The top-fiber inclusion is a Kan–Quillen weak equivalence**, for any diagram. -/
theorem fiberIncl_top_weak : SSetW.IsWeakEquivalence (fiberIncl Z ⊤) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := top_contraction Z
  let H : SSet.Homotopy (𝟙 _) (retr Z ≫ fiberIncl Z ⊤) := ⟨homot Z, h₂, h₃, by ext U ⟨⟨x, hx⟩, _⟩; exact hx.elim⟩
  refine (simplicial_homotopy_equivalence_weak (fiberIncl Z ⊤) (retr Z) ?_ ?_).1
  · rw [h₁]; exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _ (SimpHomotopic.of_homotopy H)

end Top

variable {B : Type u} [SmallCategory B]

lemma baseMap_map {A : Type u} [SmallCategory A] (F : A ⥤ B) {Y Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y') :
    baseMap Y F ≫ map φ = map (Functor.whiskerLeft F φ) ≫ baseMap Y' F := rfl

/-- The pullback of `R_B Y` along `τ` is the relative nerve of `F^* Y`. -/
lemma isPullback_simplex {r : ℕ} (Y : B ⥤ SSet.{u}) (τ : (Δ[r] : SSet.{u}) ⟶ nerve B)
    (F : ULift.{u} (Fin (r + 1)) ⥤ B) (hF : nerveMap F = (stdSimplex.isoNerve.{u} r).inv ≫ τ) :
    IsPullback (baseMap Y F) (proj (F ⋙ Y) ≫ (stdSimplex.isoNerve.{u} r).inv) (proj Y) τ :=
  (baseMap_isPullback (Y := Y) F).of_iso (Iso.refl _) (Iso.refl _) (stdSimplex.isoNerve.{u} r).symm (Iso.refl _)
    (by simp) (by simp) (by simp) (by rw [hF]; simp)

/-! ### Functorial Kan replacement -/

end RelNerve

end StableAdams.SectionedFibrationClassification
