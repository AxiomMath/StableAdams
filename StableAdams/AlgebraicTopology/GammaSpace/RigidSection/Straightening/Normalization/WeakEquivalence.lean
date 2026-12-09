module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningMaps
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sectionwise weak comparisons for the normalized straightened object

* `secVtx X n S`: a vertex of the zero-grade sections of any `X : RigSObj` at any support (the base point of `X`
  retracted to `S`), so the vertex hypotheses of `weq_nq_zero` are discharged, not assumed;
* `weq_sRig`: the straightened source map is a sectionwise weak equivalence when `z` and `g₀` are equivalences
  (`sRig ≫ prM = z ≫ iM`, right properness for `prM`);
* `weq_nq`: the normalization quotient is a weak equivalence at every grade (an isomorphism at positive grades, the
  contractibility argument at grade zero, from degreewise subsingleton zero-grade sections of `A` and `B`);
* **`isEquiv_nSrcHom`**: the source comparison `A₁ ⟶ nObj` is an equivalence of `RigSObj`.
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-- A vertex of the zero-grade sections at any support. -/
def secVtx (X : RigSObj.{u}) (n : ℕ) (S : RS n) : ((X.X.sec n (zv (FinPt.of n))).obj S) _⦋0⦌ :=
  SSet.yonedaEquiv (secPt X n ≫ (X.X.sec n _).map (retr (le_fullRS n S)))

variable {A B D G : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (f₁ : D ⟶ G)
  {A₁ : RigSObj.{u}} (z : A₁ ⟶ A) (t₁ : A₁ ⟶ D) (hsq : t₁ ≫ g₀ = z ≫ f₀)

theorem weq_sRig (hz : RigSObj.IsEquiv z) (hg : RigSObj.IsEquiv g₀) (n : ℕ) (J : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((sRig f₀ g₀ z t₁ hsq n J).app S) := by
  have h1 : SSetW.IsWeakEquivalence
      ((sRig f₀ g₀ z t₁ hsq n J).app S ≫ (prM (secNat f₀ n J) (secNat g₀ n J)).app S) := by
    rw [sRig_pr]
    exact SSetW.IsWeakEquivalence.comp (hz n J S) (weq_iM _ S)
  exact SSetW.IsWeakEquivalence.of_comp_left (weq_prM _ _ (objWeak_secNat hg n J) S) h1

theorem weq_nq (hg : RigSObj.IsEquiv g₀) (hA : ∀ (n : ℕ) (S : RS n), DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
    (hB : ∀ (n : ℕ) (S : RS n), DSub ((B.X.sec n (zv (FinPt.of n))).obj S)) (n : ℕ) (J : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((nq f₀ g₀ n J).app S) := by
  by_cases hJ : J = zv (FinPt.of n)
  · subst hJ
    exact weq_nq_zero f₀ g₀ hg S (hA n S) (hB n S) (secVtx A n S) (secVtx D n S)
  · have := isIso_nq_pos f₀ g₀ hJ S
    exact SSetW.isWeakEquivalence_of_isIso _

/-- **The source comparison is an equivalence of `RigSObj`.** -/
theorem isEquiv_nSrcHom (hz : RigSObj.IsEquiv z) (hg : RigSObj.IsEquiv g₀)
    (hA : ∀ (n : ℕ) (S : RS n), DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
    (hB : ∀ (n : ℕ) (S : RS n), DSub ((B.X.sec n (zv (FinPt.of n))).obj S)) :
    RigSObj.IsEquiv (nSrcHom f₀ g₀ z t₁ hsq) := fun n J S =>
  SSetW.IsWeakEquivalence.comp (weq_sRig f₀ g₀ z t₁ hsq hz hg n J S) (weq_nq f₀ g₀ hg hA hB n J S)

end StableAdams.ArithmeticFractureSquare.ModP.Et
