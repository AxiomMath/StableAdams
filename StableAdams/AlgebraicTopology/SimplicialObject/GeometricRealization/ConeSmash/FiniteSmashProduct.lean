module

public import StableAdams.Topology.Compactness.CompactlyGenerated.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence

@[expose] public section

/-!
# Finite `k`-product smash products

For a finite family of pointed spaces `(X j, b j)`, `KSmash X b` is the ordinary quotient of the
kified product `k(∏ⱼ Xⱼ)` collapsing the fat wedge `{p | ∃ j, pⱼ = bⱼ}` to a point.

* `smashMk_eq_iff`: two classes agree iff the tuples agree or both lie in the fat wedge;
* `smashMap`: functoriality in pointed maps.
-/

noncomputable section

open CategoryTheory Topology StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SimplicialSpaceRealization

section KSmash

variable {ι : Type} (X : ι → Type u) [∀ j, TopologicalSpace (X j)] (b : ∀ j, X j)

/-- The fat wedge in `k(∏ⱼ Xⱼ)`. -/
def fatWedge : Set (kify.{u} (∀ j, X j)) := {p | ∃ j, WithGeneratedByTopology.equiv p j = b j}

/-- The collapsing relation. -/
def SmashRel (p q : kify.{u} (∀ j, X j)) : Prop := p ∈ fatWedge X b ∧ q ∈ fatWedge X b

/-- **The finite `k`-product smash** `⋀ⱼ Xⱼ = k(∏ⱼ Xⱼ) / fat wedge`. -/
def KSmash : Type u := Quot (SmashRel X b)

instance : TopologicalSpace (KSmash X b) := inferInstanceAs (TopologicalSpace (Quot (SmashRel X b)))

instance : IsGeneratedBy tests.{u} (KSmash X b) :=
  inferInstanceAs (IsGeneratedBy tests.{u} (Quot (SmashRel X b)))

variable {X b}

/-- The quotient map. -/
def smashMk : C(kify.{u} (∀ j, X j), KSmash X b) := ⟨Quot.mk _, continuous_quot_mk⟩

/-- The class of a tuple. -/
def smashOf (x : ∀ j, X j) : KSmash X b := smashMk (WithGeneratedByTopology.equiv.symm x)

variable (X b) in
/-- The basepoint. -/
def smashBase : KSmash X b := smashOf b

theorem isQuotientMap_smashMk : IsQuotientMap (smashMk (X := X) (b := b)) := isQuotientMap_quot_mk

theorem smashMk_eq_iff {p q : kify.{u} (∀ j, X j)} [Nonempty ι] :
    (smashMk p : KSmash X b) = smashMk q ↔ p = q ∨ (p ∈ fatWedge X b ∧ q ∈ fatWedge X b) := by
  constructor
  · intro h
    change Quot.mk _ p = Quot.mk _ q at h
    have := Quot.eqvGen_exact h
    clear h
    induction this with
    | rel _ _ h => exact Or.inr h
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => rcases ih with h | h; exact Or.inl h.symm; exact Or.inr h.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | h₁ <;> rcases ih₂ with rfl | h₂
      · exact Or.inl rfl
      · exact Or.inr h₂
      · exact Or.inr h₁
      · exact Or.inr ⟨h₁.1, h₂.2⟩
  · rintro (rfl | h)
    · rfl
    · exact Quot.sound h

theorem smashOf_eq_iff [Nonempty ι] {x y : ∀ j, X j} :
    (smashOf x : KSmash X b) = smashOf y ↔ x = y ∨ ((∃ j, x j = b j) ∧ ∃ j, y j = b j) := by
  rw [smashOf, smashOf, smashMk_eq_iff]
  simp only [fatWedge, Set.mem_ofPred_eq, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]

theorem smashOf_eq_base_iff [Nonempty ι] {x : ∀ j, X j} :
    (smashOf x : KSmash X b) = smashBase X b ↔ ∃ j, x j = b j := by
  rw [smashBase, smashOf_eq_iff]
  constructor
  · rintro (rfl | ⟨h, -⟩)
    · exact ⟨Classical.arbitrary ι, rfl⟩
    · exact h
  · intro h; exact Or.inr ⟨h, Classical.arbitrary ι, rfl⟩

theorem smashOf_of_mem {x : ∀ j, X j} {j : ι} (h : x j = b j) :
    (smashOf x : KSmash X b) = smashBase X b :=
  Quot.sound ⟨⟨j, by simpa using h⟩, ⟨j, rfl⟩⟩

theorem smashOf_surjective (s : KSmash X b) : ∃ x, smashOf x = s := by
  obtain ⟨p, rfl⟩ := Quot.exists_rep s
  exact ⟨WithGeneratedByTopology.equiv p, rfl⟩

variable {Y : ι → Type u} [∀ j, TopologicalSpace (Y j)] {b' : ∀ j, Y j}

/-- Functoriality in pointed maps. -/
def smashMap (g : ∀ j, C(X j, Y j)) (hg : ∀ j, g j (b j) = b' j) : C(KSmash X b, KSmash Y b') where
  toFun := Quot.lift (fun p => smashMk (kifyMap (ContinuousMap.piMap g) p)) fun p q h => by
    apply Quot.sound
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h
    refine ⟨⟨j, ?_⟩, ⟨k, ?_⟩⟩
    · change g j (WithGeneratedByTopology.equiv p j) = b' j; rw [hj, hg]
    · change g k (WithGeneratedByTopology.equiv q k) = b' k; rw [hk, hg]
  continuous_toFun := continuous_quot_lift _ (smashMk.continuous.comp (kifyMap _).continuous)

@[simp] theorem smashMap_smashOf (g : ∀ j, C(X j, Y j)) (hg : ∀ j, g j (b j) = b' j)
    (x : ∀ j, X j) : smashMap g hg (smashOf x) = smashOf fun j => g j (x j) := rfl

/-- A continuous map from a compact-test-generated space into `k(∏ Xⱼ)` is given by its
coordinates. -/
theorem continuous_kifyPi_of {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W]
    {g : W → ∀ j, X j} (hg : ∀ j, Continuous fun w => g w j) :
    Continuous (fun w => (WithGeneratedByTopology.equiv.symm (g w) : kify.{u} (∀ j, X j))) :=
  continuous_symm_comp (continuous_pi hg)

theorem continuous_kifyPi_apply (j : ι) :
    Continuous fun p : kify.{u} (∀ j, X j) => WithGeneratedByTopology.equiv p j :=
  (continuous_apply j).comp WithGeneratedByTopology.continuous_equiv

end KSmash

end StableAdams.SimplicialSpaceRealization
