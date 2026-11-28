module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Curve.VanishingGETwo
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebras finite over `ℂ[x₀]` have no cohomology in degrees `≥ 2`

* `redPtHomeo`: `AffPt (A ⧸ nilradical A) ≃ₜ AffPt A` (points of `A` kill nilpotents);
* **`constCoh_line_finite_two`**: for every `A` (reduced or not) finite over `ℂ[x₀]`,
  `H^{m+2}(A^{an}; k) = 0`.
-/

noncomputable section

open Set CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

lemma apply_nil_eq_zero (x : AffPt A) {a : A} (ha : a ∈ nilradical A) : x a = 0 := by
  obtain ⟨n, hn⟩ := ha
  have : x a ^ n = 0 := by rw [← map_pow, hn, map_zero]
  exact pow_eq_zero_iff'.1 this |>.1

/-- Lift a point of `A` to the reduced quotient. -/
def redLift (x : AffPt A) : AffPt (A ⧸ nilradical A) :=
  Ideal.Quotient.liftₐ (nilradical A) x fun _ ha => apply_nil_eq_zero x ha

lemma redLift_mk (x : AffPt A) (a : A) : redLift x (Ideal.Quotient.mk _ a) = x a := rfl

/-- **The points of `A` and of `A_red` agree.** -/
def redPtHomeo : AffPt (A ⧸ nilradical A) ≃ₜ AffPt A where
  toFun := comap (Ideal.Quotient.mkₐ ℂ (nilradical A))
  invFun := redLift
  left_inv y := AlgHom.ext fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rfl
  right_inv x := rfl
  continuous_toFun := continuous_comap _
  continuous_invFun := (continuous_iff _).2 fun b => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact continuous_apply a

variable (k : Type) [Field k]

instance : IsReduced (A ⧸ nilradical A) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

/-- **Every affine curve, reduced or not, has no cohomology in degrees `≥ 2`.** -/
theorem constCoh_line_finite_two (G : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin 1) ℂ →+* A).Finite) (m : ℕ) :
    ∀ e : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (AffPt A))) (m + 2), e = 0 := by
  intro e
  let G' := (Ideal.Quotient.mkₐ ℂ (nilradical A)).comp G
  have hG' : (G' : MvPolynomial (Fin 1) ℂ →+* A ⧸ nilradical A).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG
  let φ := TopCat.isoOfHomeo (X := TopCat.of (AffPt (A ⧸ nilradical A))) (Y := TopCat.of (AffPt A)) redPtHomeo
  apply (ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map φ.hom) (m + 2)).1
  rw [map_zero]
  exact constCoh_curve_two k G' hG' m _

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
