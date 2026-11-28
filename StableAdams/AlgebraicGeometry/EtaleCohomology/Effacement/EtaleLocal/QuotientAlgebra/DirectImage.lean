/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.QuotientAlgebra.NoetherPosition
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `QuotKillE` from `EtKill` of an explicit finite pushforward

* `polyHIso m : AffPt ℂ[x] ≅ ℂ^m`: the homeomorphism `polyH` as an isomorphism of spaces, with
  `polyHIso_hom : (polyHIso m).hom = polyHMap`;
* `polyHPullIso W : polyH^* (polyH⁻¹)^* W ≅ W`;
* **`quotKillE_of_coordChange_push`**: for an automorphism `T` putting `δ` in Noether position, `QuotKillE δ G n`
  follows from `EtKill` of the explicit sheaf on `ℂ^{m'}` obtained by transporting along `polyH` the finite
  pushforward to `AffPt ℂ[x₁, …, x_{m'}]` of the coordinate-changed coefficients of `G` on `AffPt(ℂ[x] ⧸ (T δ))`.
  The coefficient hypothesis of `quotKillE_of_coordChange` is discharged by `polyHPullIso`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic MvPolynomial StableAdams.AlgebraicPermutativeCategories.HigherKilling


namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The homeomorphism `AffPt ℂ[x] ≅ ℂ^m` as an isomorphism of spaces. -/
def polyHIso (m : ℕ) : TopCat.of (AffPt (MvPolynomial (Fin m) ℂ)) ≅ TopCat.of (Fin m → ℂ) :=
  TopCat.isoOfHomeo (polyH m)

lemma polyHIso_hom (m : ℕ) : (polyHIso m).hom = polyHMap := rfl

/-- Sheaves on `AffPt ℂ[x]` transported to `ℂ^m`, and the pullback identification. -/
def polyHPullIso {m : ℕ} (W : OSh (TopCat.of (AffPt (MvPolynomial (Fin m) ℂ)))) :
    (oPull polyHMap).obj ((oPull (polyHIso m).inv).obj W) ≅ W :=
  ((pullCompIso polyHMap (polyHIso m).inv).app W).symm ≪≫
    eqToIso (by rw [← polyHIso_hom, Iso.hom_inv_id]) ≪≫ (pullIdIso _).app W

set_option synthInstance.maxHeartbeats 400000 in
/-- **`QuotKillE` from `EtKill` of the explicit transported finite pushforward.** -/
theorem quotKillE_of_coordChange_push {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
    (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ)
    (hT : IsUnit (finSuccEquiv ℂ m' (T δ)).leadingCoeff) (G : OSh (TopCat.of (zSet δ))) {n : ℕ}
    (h : letI : Algebra (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
        (((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp (rename Fin.succ) :
          MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :
          MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}).toAlgebra
      haveI : IsScalarTower ℂ (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
        IsScalarTower.of_algebraMap_eq fun c => ((((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp
          (rename Fin.succ)).commutes c).symm)
      EtKill ((oPull (polyHIso m').inv).obj ((oPush (ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m') ℂ)
        (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ})))).obj
          ((oPull (ptHom (quotCoordEquiv δ T : _ →ₐ[ℂ] _))).obj
            ((oPull (qMap δ (MvPolynomial (Fin (m' + 1)) ℂ))).obj G)))) n) :
    QuotKillE δ G n :=
  quotKillE_of_coordChange δ T hT G _ (polyHPullIso _) h

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
