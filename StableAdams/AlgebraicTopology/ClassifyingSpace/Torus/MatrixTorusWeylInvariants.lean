module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.PolynomialRing
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusWeylAction
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cohomology ring of the compact torus bar and its Weyl invariants

For every finite index type `ι` (including the empty one), the `ℚ`-algebra map
`ℚ[X_i : i ∈ ι] → ⨁ₖ H^{2k}(B_sing T_ι^c; ℚ)`, `X_i ↦ z_i = (B torusChar i)^* x_U`, is an isomorphism.
It intertwines the Weyl action on the bar (conjugation by permutation unitaries) with the renaming
action `weylPolyRep` on polynomials, so the Weyl-invariant cohomology classes are exactly the images
of the symmetric polynomials, a polynomial algebra on the elementary symmetric polynomials.
-/

noncomputable section

open CategoryTheory MvPolynomial
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- Pull-back along an isomorphism of simplicial sets, as a ring isomorphism of even cohomology. -/
def evMapEquiv {K L : SSet.{0}} (e : K ≅ L) : EvenCoh L ≃+* EvenCoh K :=
  RingEquiv.ofRingHom (evMap e.hom) (evMap e.inv)
    (by
      refine DirectSum.ringHom_ext fun k a => ?_
      change evMap e.hom (evMap e.inv (evOf K k a)) = evOf K k a
      rw [evMap_evOf, evMap_evOf, ← ConcreteCategory.comp_apply, ← HQmap_comp, e.hom_inv_id,
        HQmap_id]; rfl)
    (by
      refine DirectSum.ringHom_ext fun k a => ?_
      change evMap e.inv (evMap e.hom (evOf L k a)) = evOf L k a
      rw [evMap_evOf, evMap_evOf, ← ConcreteCategory.comp_apply, ← HQmap_comp, e.inv_hom_id,
        HQmap_id]; rfl)

lemma evMapEquiv_apply {K L : SSet.{0}} (e : K ≅ L) (c : EvenCoh L) :
    evMapEquiv e c = evMap e.hom c := rfl

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- **`H^*(B_sing T_ι^c; ℚ) ≅ ℚ[X_i]`**, with `X_i ↦ z_i = (B torusChar i)^* x_U`. -/
def torusUCohomologyAlgEquiv : MvPolynomial ι ℚ ≃ₐ[ℚ] EvenCoh (singBar (torusU ι)) :=
  ((renameEquiv ℚ (Fintype.equivFin ι)).trans (torusCohomologyAlgEquiv (Fintype.card ι))).trans
    (AlgEquiv.ofRingEquiv (f := evMapEquiv (torusUBarIso ι)) (fun r => by
      exact ((evMapEquiv (torusUBarIso ι)).toRingHom.toRatAlgHom).commutes r))

lemma torusUCohomologyAlgEquiv_apply (p : MvPolynomial ι ℚ) :
    torusUCohomologyAlgEquiv ι p =
      evMap (torusUBarIso ι).hom (torusCohomologyAlgEquiv _ (rename (Fintype.equivFin ι) p)) := rfl

theorem torusUCohomologyAlgEquiv_X (i : ι) :
    torusUCohomologyAlgEquiv ι (X i) = evOf _ 1 (zU ι i) := by
  rw [torusUCohomologyAlgEquiv_apply, rename_X, torusCohomologyAlgEquiv_X, evMap_evOf]
  have := HQmap_torusUBarIso_yT ι (Fintype.equivFin ι i)
  rw [Equiv.symm_apply_apply] at this
  rw [this]

/-- The Weyl action on even cohomology. -/
def weylEv (σ : Equiv.Perm ι) : EvenCoh (singBar (torusU ι)) →+* EvenCoh (singBar (torusU ι)) :=
  evMap (singBarMap (weylConj ι σ) (continuous_weylConj ι σ))

/-- **The Weyl action corresponds to renaming**: `c_σ^* ∘ Φ = Φ ∘ rename σ⁻¹`. -/
theorem weylEv_torusUCohomologyAlgEquiv (σ : Equiv.Perm ι) (p : MvPolynomial ι ℚ) :
    weylEv ι σ (torusUCohomologyAlgEquiv ι p) =
      torusUCohomologyAlgEquiv ι (weylPolyRep ι σ⁻¹ p) := by
  have h : ((weylEv ι σ).toRatAlgHom.comp (torusUCohomologyAlgEquiv ι).toAlgHom) =
      (torusUCohomologyAlgEquiv ι).toAlgHom.comp (rename (σ⁻¹ : Equiv.Perm ι)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, rename_X]
    change (weylEv ι σ) (torusUCohomologyAlgEquiv ι (X i)) = torusUCohomologyAlgEquiv ι (X (σ⁻¹ i))
    rw [torusUCohomologyAlgEquiv_X, torusUCohomologyAlgEquiv_X]
    change weylEv ι σ (evOf _ 1 (zU ι i)) = _
    rw [weylEv, evMap_evOf, HQmap_weylConj_zU]
  exact congrArg (fun f => f p) h

/-- **Weyl-invariant cohomology = symmetric polynomials.** -/
theorem weylEv_invariant_iff (p : MvPolynomial ι ℚ) :
    (∀ σ, weylEv ι σ (torusUCohomologyAlgEquiv ι p) = torusUCohomologyAlgEquiv ι p) ↔
      p ∈ (weylPolyRep ι).invariants := by
  constructor
  · intro h σ
    have := h σ⁻¹
    rw [weylEv_torusUCohomologyAlgEquiv, inv_inv] at this
    exact (torusUCohomologyAlgEquiv ι).injective this
  · intro h σ
    rw [weylEv_torusUCohomologyAlgEquiv, h σ⁻¹]

/-- The Weyl-invariant even cohomology classes are exactly the images of the symmetric
polynomials. -/
theorem weylEv_invariant_iff_symmetric (p : MvPolynomial ι ℚ) :
    (∀ σ, weylEv ι σ (torusUCohomologyAlgEquiv ι p) = torusUCohomologyAlgEquiv ι p) ↔
      p ∈ symmetricSubalgebra ι ℚ := by
  rw [weylEv_invariant_iff, weylInvariants_eq]
  rfl

end StableAdams.ConnectiveComplexKTheory
