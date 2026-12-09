/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.Comparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.FiberStalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The general degree-zero stratum comparison for curve families

Bridges from concrete data to the hypotheses of `gStratPushStalk_bijective`:
* `gFibInv_mem`, **`isIso_gFib`**, `gFib_H0_bijective`: if `ptHom q` is a homeomorphism `AffPt C ≃ σ⁻¹ W`, the fibre
  map `ρ⁻¹{z} → σ⁻¹{z}` is an isomorphism and hence bijective on `H⁰`;
* **`gRhoInj_of_serre`**: if `ρ` is a Serre fibration over `D` and `z` has arbitrarily small contractible
  neighbourhoods inside `D`, the fibre classes of `ρ_* k` are injective on them (`serreOn_fibre_bijective'`);
* **`gStratPushStalk_bijective_curve`**: for a finite curve family `σ = curveSigma G'` with covering data, any
  subset `W` of the base, and `C` whose points are `σ⁻¹ W`, the stalk map of the degree-zero comparison is
  bijective at every `z` with small contractible neighbourhoods in the Serre locus of `ρ`. The fibre data of `σ` are
  `push_germ_eq_zero_iff` and `pushFibreClass_surjective`, valid at every base point.

This applies to the iterated strata of the `ConsLoc` recursion as soon as their points and the Serre property are
identified.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (k : Type) [Field k] {A C : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  [CommRing C] [Algebra ℂ C] [Algebra.FiniteType ℂ C] {Y : TopCat.{0}} (σ : TopCat.of (AffPt A) ⟶ Y)
  (W : Set Y) (q : A →ₐ[ℂ] C) (ρ : TopCat.of (AffPt C) ⟶ TopCat.of W)
  (hsq : ρ ≫ zIncl (Bs := Y) W = ptHom q ≫ σ)

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
include hsq in
lemma gFibInv_mem (e : AffPt C ≃ₜ (σ ⁻¹' W)) (he : ∀ χ, (e χ : AffPt A) = ptHom q χ) (z : W)
    (y : σ ⁻¹' ({(zIncl (Bs := Y) W) z} : Set Y)) (hy : y.1 ∈ σ ⁻¹' W) :
    e.symm ⟨y.1, hy⟩ ∈ ρ ⁻¹' ({z} : Set W) := by
  apply Subtype.ext
  have h1 : (ρ ≫ zIncl (Bs := Y) W) (e.symm ⟨y.1, hy⟩) = (ptHom q ≫ σ) (e.symm ⟨y.1, hy⟩) := by rw [hsq]
  have h2 : (ptHom q) (e.symm ⟨y.1, hy⟩) = y.1 := by
    rw [← he, e.apply_symm_apply]
  change (ρ ≫ zIncl (Bs := Y) W) (e.symm ⟨y.1, hy⟩) = (zIncl (Bs := Y) W) z
  rw [h1]
  change σ (ptHom q (e.symm ⟨y.1, hy⟩)) = _
  rw [h2]
  exact y.2

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
/-- **The fibre map is an isomorphism** when `ptHom q` is a homeomorphism onto `σ⁻¹ W`. -/
theorem isIso_gFib (e : AffPt C ≃ₜ (σ ⁻¹' W)) (he : ∀ χ, (e χ : AffPt A) = ptHom q χ) (z : W) :
    IsIso (gFib σ W q ρ hsq z) := by
  have hmem : ∀ y : σ ⁻¹' ({(zIncl (Bs := Y) W) z} : Set Y), y.1 ∈ σ ⁻¹' W := fun y => by
    change σ y.1 ∈ W
    rw [show σ y.1 = (zIncl (Bs := Y) W) z from y.2]
    exact z.2
  refine ⟨TopCat.ofHom ⟨fun y => ⟨e.symm ⟨y.1, hmem y⟩, gFibInv_mem σ W q ρ hsq e he z y (hmem y)⟩,
    ((e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩, ?_, ?_⟩
  · ext x : 2
    have h : e x.1 = ⟨ptHom q x.1, hmem (gFib σ W q ρ hsq z x)⟩ := Subtype.ext (he x.1)
    exact (congrArg e.symm h.symm).trans (e.symm_apply_apply x.1)
  · ext y : 2
    change ptHom q (e.symm ⟨y.1, hmem y⟩) = y.1
    rw [← he, e.apply_symm_apply]

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
/-- The fibre map induces a bijection on `H⁰`. -/
theorem gFib_H0_bijective (e : AffPt C ≃ₜ (σ ⁻¹' W)) (he : ∀ χ, (e χ : AffPt A) = ptHom q χ) (z : W) :
    Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0) := by
  have := isIso_gFib σ W q ρ hsq e he z
  exact ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map (gFib σ W q ρ hsq z)) 0

omit [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ C] in
/-- **Serre sheets give the injectivity of the stratum fibre classes.** -/
theorem gRhoInj_of_serre {D : Set W}
    (hS : IsSerreFibration (⟨D.restrictPreimage ρ, ρ.hom.continuous.restrictPreimage⟩ : C(ρ ⁻¹' D, D)))
    (z : W) (hbasis : ∀ V : Opens (TopCat.of W), z ∈ V → ∃ V' : Opens (TopCat.of W), z ∈ V' ∧ V' ≤ V ∧
      (V' : Set W) ⊆ D ∧ ContractibleSpace (V' : Set W)) :
    ∀ V : Opens (TopCat.of W), z ∈ V → ∃ V' : Opens (TopCat.of W), ∃ hz : z ∈ V', V' ≤ V ∧
      Function.Injective (ConstCoh.Hmap k (TopCat.toSSet.map (dirIncl ρ (Set.singleton_subset_iff.2 hz))) 0) := by
  intro V hzV
  obtain ⟨V', hzV', hV'V, hV'D, hc⟩ := hbasis V hzV
  exact ⟨V', hzV', hV'V, (serreOn_fibre_bijective' ρ k 0 hS (V' : Set W) hV'D hzV').1⟩

/-- **Stalk bijectivity of the degree-zero comparison for any stratum of a curve family.** For `σ = curveSigma G'` (a finite
curve family with covering data `H`), any `W ⊆ ℂ^m`, and `C` whose points are identified with `σ⁻¹ W` through
`ptHom q`, the stalk map of `σ_* k ⟶ i_*(ρ_* k)` at `z` is bijective when `ρ` is a Serre fibration over a set `D`
containing arbitrarily small contractible neighbourhoods of `z`. -/
theorem gStratPushStalk_bijective_curve {m : ℕ} (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (W : Set (Fin m → ℂ)) (q : A →ₐ[ℂ] C) (ρ : TopCat.of (AffPt C) ⟶ TopCat.of W)
    (hsq : ρ ≫ zIncl (Bs := TopCat.of (Fin m → ℂ)) W = ptHom q ≫ curveSigma G')
    (e : AffPt C ≃ₜ (curveSigma G' ⁻¹' W)) (he : ∀ χ, (e χ : AffPt A) = ptHom q χ) {D : Set W}
    (hS : IsSerreFibration (⟨D.restrictPreimage ρ, ρ.hom.continuous.restrictPreimage⟩ : C(ρ ⁻¹' D, D)))
    (z : W) (hbasis : ∀ V : Opens (TopCat.of W), z ∈ V → ∃ V' : Opens (TopCat.of W), z ∈ V' ∧ V' ≤ V ∧
      (V' : Set W) ⊆ D ∧ ContractibleSpace (V' : Set W)) :
    Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := TopCat.of (Fin m → ℂ)) W) z)).map
        (gStratPushHom k (curveSigma G') W q ρ hsq).hom ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := TopCat.of (Fin m → ℂ)) W)
          ((oPush ρ).obj (kX k C)).obj z)) :=
  gStratPushStalk_bijective k (curveSigma G') W q ρ hsq z (gFib_H0_bijective k (curveSigma G') W q ρ hsq e he z)
    (fun V hV s h => (push_germ_eq_zero_iff k hG' hH hcov V hV s).2 h)
    (fun e' => pushFibreClass_surjective k hG' hH hcov _ e')
    (gRhoInj_of_serre (Y := TopCat.of (Fin m → ℂ)) k W ρ hS z hbasis)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
