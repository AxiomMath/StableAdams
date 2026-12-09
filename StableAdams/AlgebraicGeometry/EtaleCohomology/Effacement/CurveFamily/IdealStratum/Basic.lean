/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Quotient
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.Comparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BaseCoordinateChange
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.StalkBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strata of a curve family given by ideals of base polynomials

For a curve family `G' : ℂ[x₀, …, x_m] → A` with `σ = curveSigma G'` and an ideal `I ⊆ ℂ[x₁, …, x_m]`:
* `idealW I = V(I) ⊆ ℂ^m`;
* `idealJ G' I = √(I · A)`, with `mem_zeroSet_idealJ_iff`: a point of `A` kills `√(I · A)` iff it lies over `V(I)`;
* `idealE`: the homeomorphism `AffPt(A ⧸ √(I · A)) ≃ σ⁻¹ V(I)` (`quotPtHomeo`), with `idealE_val`;
* `idealRho`, `idealRho_sq`: the stratum projection `ρ : AffPt(A ⧸ √(I · A)) → V(I)` and its square with `σ`;
* **`idealStratPushStalk_bijective`**: the degree-zero comparison `σ_* k ⟶ i_*(ρ_* k)` over `V(I)` is stalkwise
  bijective at every point of `V(I)` with small contractible neighbourhoods in the Serre locus of `ρ`.

Every stratum of the recursion arises this way, for one uniform construction. For `I = (δ)` this is the hypersurface
stratum `{δ = 0}`, and for iterated strata `I = (δ, δ₀ ∘ tail)` and so on. The original `x₀` and `σ` are kept, and all
components of `σ⁻¹ V(I)` are retained.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (I : Ideal (MvPolynomial (Fin m) ℂ))

/-- The stratum `V(I) ⊆ ℂ^m` of an ideal of base polynomials. -/
def idealW : Set (Fin m → ℂ) := {z | ∀ f ∈ I, MvPolynomial.eval z f = 0}

/-- The ideal of the points of the family over `V(I)`: `√(I · A)`. -/
def idealJ : Ideal A :=
  (I.map ((G'.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) : MvPolynomial (Fin m) ℂ →+* A)).radical

/-- A point of the family kills `√(I · A)` iff it lies over `V(I)`. -/
theorem mem_zeroSet_idealJ_iff (χ : AffPt A) :
    χ ∈ HigherKilling.zeroSet (idealJ G' I) ↔ curveSigma G' χ ∈ idealW I := by
  constructor
  · intro h f hf
    rw [eval_curveSigma]
    exact h _ (Ideal.le_radical (Ideal.mem_map_of_mem _ hf))
  · intro h a ha
    obtain ⟨n, hn⟩ := ha
    have hle : I.map ((G'.comp (rename Fin.succ) : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) : MvPolynomial (Fin m) ℂ →+* A) ≤
        RingHom.ker (χ : A →+* ℂ) := by
      rw [Ideal.map_le_iff_le_comap]
      intro f hf
      change χ (G' (rename Fin.succ f)) = 0
      rw [← eval_curveSigma]
      exact h f hf
    have h1 : χ (a ^ n) = 0 := hle hn
    rw [map_pow] at h1
    exact pow_eq_zero_iff'.1 h1 |>.1

/-- **The points of `A ⧸ √(I · A)` are the points of the family over `V(I)`.** -/
def idealE : AffPt (A ⧸ idealJ G' I) ≃ₜ (curveSigma G' ⁻¹' idealW I) :=
  (quotPtHomeo (idealJ G' I)).trans (Homeomorph.setCongr (Set.ext fun χ => mem_zeroSet_idealJ_iff G' I χ))

lemma idealE_val (χ : AffPt (A ⧸ idealJ G' I)) :
    (idealE G' I χ : AffPt A) = ptHom (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) χ := rfl

lemma idealRho_mem (χ : AffPt (A ⧸ idealJ G' I)) :
    curveSigma G' (ptHom (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) χ) ∈ idealW I :=
  (idealE G' I χ).2

/-- The stratum projection `ρ : AffPt(A ⧸ √(I · A)) → V(I)`. -/
def idealRho : TopCat.of (AffPt (A ⧸ idealJ G' I)) ⟶ TopCat.of (idealW I) :=
  TopCat.ofHom ⟨fun χ => ⟨curveSigma G' (ptHom (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) χ), idealRho_mem G' I χ⟩,
    (((curveSigma G').hom.continuous.comp (ptHom (Ideal.Quotient.mkₐ ℂ (idealJ G' I))).hom.continuous)).subtype_mk _⟩

lemma idealRho_sq : idealRho G' I ≫ zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I) =
    ptHom (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) ≫ curveSigma G' := rfl

variable [Algebra.FiniteType ℂ A]

instance finiteType_idealQuot : Algebra.FiniteType ℂ (A ⧸ idealJ G' I) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) (Ideal.Quotient.mkₐ_surjective ℂ _)

/-- **The degree-zero stratum comparison over `V(I)` is stalkwise bijective on the Serre sheets.** -/
theorem idealStratPushStalk_bijective (k : Type) [Field k] (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) {D : Set (idealW I)}
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D)))
    (z : idealW I) (hbasis : ∀ V : Opens (TopCat.of (idealW I)), z ∈ V → ∃ V' : Opens (TopCat.of (idealW I)),
      z ∈ V' ∧ V' ≤ V ∧ (V' : Set (idealW I)) ⊆ D ∧ ContractibleSpace (V' : Set (idealW I))) :
    Function.Bijective (ConcreteCategory.hom
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} ((zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I)) z)).map
        (gStratPushHom k (curveSigma G') (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
          (idealRho_sq G' I)).hom ≫
          TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))
          ((oPush (idealRho G' I)).obj (kX k (A ⧸ idealJ G' I))).obj z)) :=
  gStratPushStalk_bijective_curve k G' hG' hH hcov (idealW I) (Ideal.Quotient.mkₐ ℂ (idealJ G' I)) (idealRho G' I)
    (idealRho_sq G' I) (idealE G' I) (idealE_val G' I) hS z hbasis

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
