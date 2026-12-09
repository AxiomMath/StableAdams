module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.FiniteSmashProduct
public import Mathlib.Topology.Homotopy.Equiv
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.Homeomorph
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Smashes of pointed homotopy equivalences

For pointed spaces `(X_j, b_j)` (finite index) and a family of homotopies `H_j : X_j × I → X_j` fixing the
basepoint:

* `smashHomotopy`: the induced homotopy `⋀ X_j × I → ⋀ X_j`, `[x, t] ↦ [H_j (x_j, t)]`;
* **`smashHE`**: a family of basepoint-preserving maps `f_j`, `g_j` with basepoint-fixing homotopies
  `g_j ∘ f_j ≃ id`, `f_j ∘ g_j ≃ id` gives the homotopy equivalence `smashMap f : ⋀ X_j ≃ₕ ⋀ Y_j`.
-/

noncomputable section

open Topology StableAdams.ArithmeticFractureSquare.CompactTest unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

open StableAdams.SimplicialSpaceRealization

variable {ι : Type} {X : ι → Type} [∀ j, TopologicalSpace (X j)] (b : ∀ j, X j)

/-- The smash of basepoint-fixing homotopies. -/
def smashHomotopy (H : ∀ j, C(X j × I, X j)) (hb : ∀ j t, H j (b j, t) = b j) :
    C(KSmash X b × I, KSmash X b) where
  toFun p := Quot.lift (fun q : kify.{0} (∀ j, X j) =>
      smashMk (WithGeneratedByTopology.equiv.symm fun j => H j (WithGeneratedByTopology.equiv q j, p.2) :
        kify.{0} (∀ j, X j))) (fun q q' h => by
      apply Quot.sound
      obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := h
      refine ⟨⟨j, ?_⟩, ⟨k, ?_⟩⟩
      · change H j (WithGeneratedByTopology.equiv q j, p.2) = b j; rw [hj, hb]
      · change H k (WithGeneratedByTopology.equiv q' k, p.2) = b k; rw [hk, hb]) p.1
  continuous_toFun := by
    refine (isQuotientMap_smashMk (X := X) (b := b)).continuous_lift_prod_left
      (g := fun p : KSmash X b × I => _) ?_
    refine smashMk.continuous.comp (continuous_kifyPi_of fun j => ?_)
    exact (H j).continuous.comp (((continuous_kifyPi_apply j).comp continuous_fst).prodMk continuous_snd)

theorem smashHomotopy_smashOf (H : ∀ j, C(X j × I, X j)) (hb : ∀ j t, H j (b j, t) = b j) (x : ∀ j, X j) (t : I) :
    smashHomotopy b H hb (smashOf x, t) = smashOf fun j => H j (x j, t) := by
  change StableAdams.SimplicialSpaceRealization.smashMk (WithGeneratedByTopology.equiv.symm fun j =>
    H j (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv.symm x) j, t)) = _
  rw [Equiv.apply_symm_apply]; rfl

variable {Y : ι → Type} [∀ j, TopologicalSpace (Y j)] {b} {b' : ∀ j, Y j}

/-- A homotopy `smashMap g ∘ smashMap f ≃ id` from factorwise basepoint-fixing homotopies. -/
def smashHomotopyMk (f : ∀ j, C(X j, Y j)) (hf : ∀ j, f j (b j) = b' j) (g : ∀ j, C(Y j, X j))
    (hg : ∀ j, g j (b' j) = b j) (H : ∀ j, C(X j × I, X j)) (hb : ∀ j t, H j (b j, t) = b j)
    (h0 : ∀ j x, H j (x, 0) = g j (f j x)) (h1 : ∀ j x, H j (x, 1) = x) :
    ContinuousMap.Homotopy ((smashMap g hg).comp (smashMap f hf)) (ContinuousMap.id (KSmash X b)) where
  toFun p := smashHomotopy b H hb (p.2, p.1)
  continuous_toFun := (smashHomotopy b H hb).continuous.comp (continuous_snd.prodMk continuous_fst)
  map_zero_left z := by
    obtain ⟨x, rfl⟩ := smashOf_surjective z
    change smashHomotopy b H hb (smashOf x, 0) = smashMap g hg (smashMap f hf (smashOf x))
    rw [smashHomotopy_smashOf, smashMap_smashOf, smashMap_smashOf]
    exact congrArg smashOf (funext fun j => h0 j (x j))
  map_one_left z := by
    obtain ⟨x, rfl⟩ := smashOf_surjective z
    change smashHomotopy b H hb (smashOf x, 1) = smashOf x
    rw [smashHomotopy_smashOf]
    exact congrArg smashOf (funext fun j => h1 j (x j))

/-- **Smashes of pointed homotopy equivalences are homotopy equivalences.** -/
def smashHE (f : ∀ j, C(X j, Y j)) (hf : ∀ j, f j (b j) = b' j) (g : ∀ j, C(Y j, X j))
    (hg : ∀ j, g j (b' j) = b j) (H : ∀ j, C(X j × I, X j)) (hb : ∀ j t, H j (b j, t) = b j)
    (h0 : ∀ j x, H j (x, 0) = g j (f j x)) (h1 : ∀ j x, H j (x, 1) = x)
    (K : ∀ j, C(Y j × I, Y j)) (kb : ∀ j t, K j (b' j, t) = b' j)
    (k0 : ∀ j y, K j (y, 0) = f j (g j y)) (k1 : ∀ j y, K j (y, 1) = y) :
    ContinuousMap.HomotopyEquiv (KSmash X b) (KSmash Y b') where
  toFun := smashMap f hf
  invFun := smashMap g hg
  left_inv := ⟨smashHomotopyMk f hf g hg H hb h0 h1⟩
  right_inv := ⟨smashHomotopyMk g hg f hf K kb k0 k1⟩

theorem smashHE_toFun (f : ∀ j, C(X j, Y j)) (hf : ∀ j, f j (b j) = b' j) (g : ∀ j, C(Y j, X j))
    (hg : ∀ j, g j (b' j) = b j) (H : ∀ j, C(X j × I, X j)) (hb : ∀ j t, H j (b j, t) = b j)
    (h0 : ∀ j x, H j (x, 0) = g j (f j x)) (h1 : ∀ j x, H j (x, 1) = x)
    (K : ∀ j, C(Y j × I, Y j)) (kb : ∀ j t, K j (b' j, t) = b' j)
    (k0 : ∀ j y, K j (y, 0) = f j (g j y)) (k1 : ∀ j y, K j (y, 1) = y) :
    (smashHE f hf g hg H hb h0 h1 K kb k0 k1).toFun = smashMap f hf := rfl

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
