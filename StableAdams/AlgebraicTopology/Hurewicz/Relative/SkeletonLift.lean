module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Lifting a relative skeleton along a map with the RLP against low boundary inclusions

For a monomorphism `i : K ⟶ M` of simplicial sets, a map `p : E ⟶ M`, a map `j : K ⟶ E` with `j ≫ p = i`, and
`D : ℕ` such that `p` has the right lifting property against `∂Δ[d] ⟶ Δ[d]` for every `d < D`, there is
`s : skeletonOfMono i D ⟶ E` with `s ≫ p` the inclusion and `s` extending `j` (`exists_skeletonOfMono_lift`).

The proof is a finite induction along Mathlib's relative cell structure of a monomorphism
(`SSet.relativeCellComplexOfMono.isPushout`): each stage is a cobase change of a coproduct of boundary inclusions,
so it has the left lifting property against `p` (`MorphismProperty.llp` is stable under coproducts,
`IsPushout.hasLiftingProperty`).
-/

open CategoryTheory Limits Simplicial MorphismProperty

universe u

namespace StableAdams.ConnectiveComplexKTheory.Connectivity

open SSet

variable {K M E : SSet.{u}} (i : K ⟶ M) (p : E ⟶ M)

lemma range_le_skeletonOfMono (D : ℕ) : Subcomplex.range i ≤ skeletonOfMono i D := le_sup_left

/-- The `D`-th relative skeleton receives `K`. -/
abbrev toSkel (D : ℕ) : K ⟶ (skeletonOfMono i D : SSet.{u}) :=
  Subcomplex.lift i (range_le_skeletonOfMono i D)

lemma toSkel_ι (D : ℕ) : toSkel i D ≫ (skeletonOfMono i D).ι = i := rfl

lemma toSkel_succ (D : ℕ) : toSkel i D ≫ relativeCellComplexOfMono.r i D = toSkel i (D + 1) := rfl

/-- The stage `skeletonOfMono i D ⟶ skeletonOfMono i (D + 1)` lifts against `p` if `∂Δ[D] ⟶ Δ[D]` does. -/
lemma hasLiftingProperty_r (D : ℕ) [HasLiftingProperty (boundary.{u} D).ι p] :
    HasLiftingProperty (relativeCellComplexOfMono.r i D) p := by
  have hl : (MorphismProperty.ofHoms fun _ : Unit => p).llp (relativeCellComplexOfMono.l i D) :=
    MorphismProperty.colimMap _ (fun _ => fun _ _ g hg => by cases hg; exact ‹HasLiftingProperty (boundary.{u} D).ι p›)
  have : HasLiftingProperty (relativeCellComplexOfMono.l i D) p := hl p (MorphismProperty.ofHoms.mk ())
  exact (relativeCellComplexOfMono.isPushout i D).hasLiftingProperty p

variable {i p}

lemma exists_lift_range [Mono i] (j : K ⟶ E) (hj : j ≫ p = i) (S : M.Subcomplex) (hS : S = Subcomplex.range i)
    (hle : Subcomplex.range i ≤ S) :
    ∃ s : (S : SSet.{u}) ⟶ E, s ≫ p = S.ι ∧ Subcomplex.lift i hle ≫ s = j := by
  subst hS
  have he : Subcomplex.lift i hle = Subcomplex.toRange i := by
    rw [← cancel_mono (Subcomplex.range i).ι]; rfl
  refine ⟨inv (Subcomplex.toRange i) ≫ j, ?_, ?_⟩
  · rw [Category.assoc, hj, ← cancel_epi (Subcomplex.toRange i), IsIso.hom_inv_id_assoc]; rfl
  · rw [he, IsIso.hom_inv_id_assoc]

/-- **The skeletal lift.** -/
theorem exists_skeletonOfMono_lift [Mono i] (j : K ⟶ E) (hj : j ≫ p = i) (D : ℕ)
    (hp : ∀ d < D, HasLiftingProperty (boundary.{u} d).ι p) :
    ∃ s : (skeletonOfMono i D : SSet.{u}) ⟶ E, s ≫ p = (skeletonOfMono i D).ι ∧ toSkel i D ≫ s = j := by
  induction D with
  | zero => exact exists_lift_range j hj _ (skeletonOfMono_zero i) _
  | succ D ih =>
    obtain ⟨s, hs, hsj⟩ := ih fun d hd => hp d (Nat.lt_succ_of_lt hd)
    have := hp D (Nat.lt_succ_self D)
    have := hasLiftingProperty_r i p D
    have sq : CommSq s (relativeCellComplexOfMono.r i D) p (skeletonOfMono i (D + 1)).ι := ⟨by rw [hs]; rfl⟩
    refine ⟨sq.lift, sq.fac_right, ?_⟩
    rw [← toSkel_succ, Category.assoc, sq.fac_left, hsj]

end StableAdams.ConnectiveComplexKTheory.Connectivity
