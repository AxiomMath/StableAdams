module

public import StableAdams.Topology.Covering.PuncturedPlane.Cohomology
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction vanishing across a deformation retraction

For subsets `A ⊆ N` of a
space `T`, a retraction `r : N → A` and a homotopy from the identity of `N` to `i ∘ r`, a `ConstCoh` class on `T`
vanishing on `A` vanishes on `N`. The inclusion `A → N` is a homotopy equivalence (inverse `r`), hence a weak
homotopy equivalence, hence bijective on `ConstCoh` (`Hmap_bijective_of_isWeakEquivalence`), and the
inclusions satisfy `inclU A = inclAN ≫ inclU N` on the nose.

* `inclAN`, `inclU_eq_comp`: the inclusion `A → N` and the composition equation;
* `retractHEquiv`: the homotopy equivalence `A ≃ₕ N` from the retraction data;
* **`restrict_zero_of_retract`**.
-/

noncomputable section

open CategoryTheory StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {T : TopCat.{0}} {A N : Set T} (hAN : A ⊆ N)

/-- The inclusion `A → N`. -/
def inclAN : TopCat.of A ⟶ TopCat.of N := TopCat.ofHom ⟨Set.inclusion hAN, continuous_inclusion hAN⟩

lemma inclU_eq_comp : inclU A = inclAN hAN ≫ inclU N := rfl

/-- The homotopy equivalence `A ≃ₕ N` given by a retraction and a homotopy `id ≃ i ∘ r`. -/
def retractHEquiv (r : C(N, A)) (hr : ∀ a : A, r (Set.inclusion hAN a) = a)
    (H : ContinuousMap.Homotopy (ContinuousMap.id N) ((⟨Set.inclusion hAN, continuous_inclusion hAN⟩ : C(A, N)).comp r)) :
    ContinuousMap.HomotopyEquiv A N where
  toFun := ⟨Set.inclusion hAN, continuous_inclusion hAN⟩
  invFun := r
  left_inv := by
    have : r.comp (⟨Set.inclusion hAN, continuous_inclusion hAN⟩ : C(A, N)) = ContinuousMap.id A :=
      ContinuousMap.ext fun a => hr a
    rw [this]
  right_inv := ⟨H.symm⟩

/-- **A class vanishing on `A` vanishes on a neighbourhood `N` deformation retracting onto `A`.** -/
theorem restrict_zero_of_retract (k : Type) [Field k] (r : C(N, A)) (hr : ∀ a : A, r (Set.inclusion hAN a) = a)
    (H : ContinuousMap.Homotopy (ContinuousMap.id N) ((⟨Set.inclusion hAN, continuous_inclusion hAN⟩ : C(A, N)).comp r))
    (n : ℕ) (c : ConstCoh.H k (TopCat.toSSet.obj T) n)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map (inclU A)) n c = 0) :
    ConstCoh.Hmap k (TopCat.toSSet.map (inclU N)) n c = 0 := by
  have hw : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (inclAN hAN).hom :=
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv (retractHEquiv hAN r hr H)
  have hinj := (ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ (AnalyticMiddle.sing_weq _ hw) n).1
  apply hinj
  rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, ← inclU_eq_comp, hc, map_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
