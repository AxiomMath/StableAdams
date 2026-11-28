module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.CompactModelExtension
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.ModerateAlgebraOfFiniteEtale
import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal curves: the integral closure is the coordinate ring

Let `A` be an integrally closed domain over `ℂ`, finite over `ℂ[t]`. Let `R` be a localization
`A[1/g]`, `g = ∏_{s ∈ S} (t - s)`, which is a finite étale `AS S`-algebra. Let `pR : AffPt R → ℂ ∖ S` be
the point covering.

* `eval_injective`: on a reduced finitely generated `ℂ`-algebra, an element vanishing at every
  complex point is zero (Nullstellensatz);
* `eval_algebraMap_poly`: `x (f(t)) = f(pR x)`;
* `mem_range_of_isIntegral`: elements of `R` integral over `ℂ[t]` come from `A`, by normality;
* **`θA : A →ₐ[ℂ] Cint S (pR S R)`**, `a ↦ (x ↦ x a)`, and **`bijective_θA`**: the integral closure of
  `ℂ[t]` in the moderate holomorphic functions on `Z°(ℂ) = AffPt R` is exactly `A`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Nullstellensatz**: on a reduced finitely generated `ℂ`-algebra, functions vanishing at all
complex points are zero. -/
theorem eval_injective {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [IsReduced R]
    {r : R} (h : ∀ χ : R →ₐ[ℂ] ℂ, χ r = 0) : r = 0 := by
  have hjac : r ∈ (⊥ : Ideal R).jacobson := by
    refine Ideal.mem_sInf.2 fun m hm => ?_
    have : m.IsMaximal := hm.2
    obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq m
    rw [← hχ, RingHom.mem_ker]
    exact h χ
  have hJ : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℂ)
  rw [hJ.out' ⊥ Ideal.isRadical_bot] at hjac
  exact hjac

section curve

variable {S : Finset ℂ} {A R : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra ℂ[X] A]
  [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]
  [CommRing R] [Algebra ℂ R] [Algebra A R] [IsScalarTower ℂ A R] [Algebra (AS S) R]
  [IsScalarTower ℂ (AS S) R] [Algebra ℂ[X] R] [IsScalarTower ℂ[X] A R] [IsScalarTower ℂ[X] (AS S) R]
  [Module.Finite (AS S) R] [Algebra.Etale (AS S) R]

omit [IsDomain A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A] [IsScalarTower ℂ A R]
  [IsScalarTower ℂ[X] A R] [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] in
/-- Polynomials in `t` evaluate through the coordinate. -/
lemma eval_algebraMap_poly (x : AffPt R) (f : ℂ[X]) :
    x (algebraMap ℂ[X] R f) = f.eval ((pR S R x : ℂ)) := by
  rw [IsScalarTower.algebraMap_apply ℂ[X] (AS S) R]
  set ψ : AffPt (AS S) := AffPt.comap (φR S R) x
  change ψ (algebraMap ℂ[X] (AS S) f) = _
  have h0 : ψ.comp (IsScalarTower.toAlgHom ℂ ℂ[X] (AS S)) = aeval (ψ (XAS S)) :=
    Polynomial.algHom_ext (by simp [XAS])
  have := congrArg (fun φ : ℂ[X] →ₐ[ℂ] ℂ => φ f) h0
  rw [show ((pR S R x : ℂ)) = ψ (XAS S) from rfl]
  simpa [Polynomial.coe_aeval_eq_eval] using this

variable [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R]

omit [Module.Finite ℂ[X] A] [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsScalarTower ℂ A R]
  [IsScalarTower ℂ ℂ[X] A] [IsScalarTower ℂ (AS S) R] [IsScalarTower ℂ[X] A R]
  [IsScalarTower ℂ[X] (AS S) R] in
omit [IsDomain A] [Algebra ℂ A] in
lemma gS_ne_zero_A (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    algebraMap ℂ[X] A (gS S) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap ℂ[X] A)]
  refine fun h => ?_
  have := hinj h
  rw [gS] at this
  exact (Finset.prod_ne_zero_iff.2 fun s _ => X_sub_C_ne_zero s) this

omit [Module.Finite ℂ[X] A] [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsScalarTower ℂ A R]
  [IsScalarTower ℂ ℂ[X] A] [IsScalarTower ℂ (AS S) R] [IsScalarTower ℂ[X] A R]
  [IsScalarTower ℂ[X] (AS S) R] in
variable (S) in
include S in
lemma injective_algebraMap_AR (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    Function.Injective (algebraMap A R) :=
  IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (gS_ne_zero_A (S := S) hinj))

omit [Module.Finite ℂ[X] A] [Module.Finite (AS S) R] [Algebra.Etale (AS S) R] [IsScalarTower ℂ A R]
  [IsScalarTower ℂ ℂ[X] A] [IsScalarTower ℂ (AS S) R] [IsScalarTower ℂ[X] (AS S) R] in
variable (S) in
include S in
/-- **Normality**: elements of `R = A[1/g]` integral over `A` lie in `A`. -/
theorem mem_range_of_isIntegral [IsIntegrallyClosed A] (hinj : Function.Injective (algebraMap ℂ[X] A))
    {r : R} (hr : IsIntegral A r) : r ∈ Set.range (algebraMap A R) := by
  classical
  set K := FractionRing A
  have hg := gS_ne_zero_A (S := S) hinj
  let lift : R →ₐ[A] K := IsLocalization.liftAlgHom (M := Submonoid.powers (algebraMap ℂ[X] A (gS S)))
    (f := Algebra.ofId A K) fun y => by
      obtain ⟨n, hn⟩ := y.2
      change IsUnit (algebraMap A K y)
      rw [← hn, map_pow]
      exact (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hg)).pow n
  have hK : IsIntegral A (lift r) := hr.map lift
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.1 hK
  refine ⟨a, ?_⟩
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
    (Submonoid.powers (algebraMap ℂ[X] A (gS S))) r
  have h1 : lift (IsLocalization.mk' R b (⟨_, n, rfl⟩ : Submonoid.powers (algebraMap ℂ[X] A (gS S)))) =
      algebraMap A K b / algebraMap A K (algebraMap ℂ[X] A (gS S)) ^ n := by
    rw [eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hg)), ← map_pow]
    have := congrArg lift (IsLocalization.mk'_spec R b
      (⟨_, n, rfl⟩ : Submonoid.powers (algebraMap ℂ[X] A (gS S))))
    rw [map_mul, AlgHom.commutes, AlgHom.commutes] at this
    exact this
  rw [h1, eq_div_iff (pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective A K)).2 hg)), ← map_pow,
    ← map_mul] at ha
  have h2 := IsFractionRing.injective A K ha
  rw [IsLocalization.eq_mk'_iff_mul_eq, ← map_mul, h2]

omit [IsLocalization.Away (algebraMap ℂ[X] A (gS S)) R] [IsDomain A] in
/-- Elements of `A` give integral moderate holomorphic functions on `AffPt R`. -/
lemma mem_Cint_eval (a : A) :
    ∃ h : (fun x : AffPt R => x (algebraMap A R a)) ∈ modAlg S (pR S R),
      (⟨_, h⟩ : modAlg S (pR S R)) ∈ Cint S (pR S R) := by
  have hmem : (fun x : AffPt R => x (algebraMap A R a)) ∈ modAlg S (pR S R) :=
    (mem_modAlg_iff _).2 ⟨_, rfl⟩
  refine ⟨hmem, ?_⟩
  set b : modAlg S (pR S R) := ⟨_, hmem⟩ with hb
  obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := ℂ[X]) a
  refine ⟨P, hPm, Subtype.ext (funext fun x => ?_)⟩
  have h1 : ((P.eval₂ (polyB S (pR S R)).toRingHom b : modAlg S (pR S R)) : AffPt R → ℂ) x =
      (evB (S := S) (p := pR S R) x).toRingHom (P.eval₂ (polyB S (pR S R)).toRingHom b) := rfl
  rw [h1, Polynomial.hom_eval₂]
  have h2 := congrArg (fun y => x (algebraMap A R y)) hP
  simp only [map_zero] at h2
  change ((x : R →+* ℂ).comp (algebraMap A R)) (P.eval₂ (algebraMap ℂ[X] A) a) = 0 at h2
  rw [Polynomial.hom_eval₂] at h2
  convert h2 using 2
  · refine RingHom.ext fun f => ?_
    change (evB (S := S) (p := pR S R) x) (polyB S (pR S R) f) = x (algebraMap A R (algebraMap ℂ[X] A f))
    rw [evB_apply, polyB_apply, ← IsScalarTower.algebraMap_apply, eval_algebraMap_poly (S := S)]
  · rfl

variable (S R) in
/-- **`A → Cint`**: `a ↦ (x ↦ x a)`. -/
def θA : A →ₐ[ℂ] Cint S (pR S R) where
  toFun a := ⟨⟨_, (mem_Cint_eval (S := S) (R := R) a).1⟩, (mem_Cint_eval (S := S) (R := R) a).2⟩
  map_one' := Subtype.ext (Subtype.ext (funext fun x => by simp))
  map_mul' a b := Subtype.ext (Subtype.ext (funext fun x => by simp))
  map_zero' := Subtype.ext (Subtype.ext (funext fun x => by simp))
  map_add' a b := Subtype.ext (Subtype.ext (funext fun x => by simp))
  commutes' c := Subtype.ext (Subtype.ext (funext fun x => by
    simp only
    rw [← IsScalarTower.algebraMap_apply ℂ A R]
    exact x.commutes c))

lemma θA_apply (a : A) (x : AffPt R) :
    (((θA S R a : Cint S (pR S R)) : modAlg S (pR S R)) : AffPt R → ℂ) x = x (algebraMap A R a) := rfl

/-- **For normal `A`, `Cint = A`.** -/
theorem bijective_θA [IsIntegrallyClosed A] (hinj : Function.Injective (algebraMap ℂ[X] A)) :
    Function.Bijective (θA (A := A) S R) := by
  have : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors R
    (M := Submonoid.powers (algebraMap ℂ[X] A (gS S)))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (gS_ne_zero_A (S := S) hinj))
  have : Algebra.FiniteType ℂ R := Algebra.FiniteType.trans (S := AS S) inferInstance inferInstance
  constructor
  · refine (injective_iff_map_eq_zero (θA (A := A) S R)).2 fun a ha => ?_
    have h1 : ∀ χ : R →ₐ[ℂ] ℂ, χ (algebraMap A R a) = 0 := fun χ => by
      have := congrArg (fun c : Cint S (pR S R) => ((c : modAlg S (pR S R)) : AffPt R → ℂ) χ) ha
      simpa [θA_apply] using this
    exact injective_algebraMap_AR S hinj ((eval_injective h1).trans (map_zero _).symm)
  · intro c
    obtain ⟨r, hr⟩ := (mem_modAlg_iff ((c : modAlg S (pR S R)) : AffPt R → ℂ)).1 (c : modAlg S (pR S R)).2
    obtain ⟨Q, hQm, hQ⟩ := c.2
    have hint : IsIntegral ℂ[X] r := by
      refine ⟨Q, hQm, eval_injective fun x => ?_⟩
      have h1 := congrArg (fun b : modAlg S (pR S R) => (b : AffPt R → ℂ) x) hQ
      have h1' : (evB (S := S) (p := pR S R) x).toRingHom
          (Q.eval₂ (polyB S (pR S R)).toRingHom (c : modAlg S (pR S R))) = 0 := h1
      rw [Polynomial.hom_eval₂] at h1'
      change (x : R →+* ℂ) (Q.eval₂ (algebraMap ℂ[X] R) r) = 0
      rw [Polynomial.hom_eval₂]
      convert h1' using 2
      · refine RingHom.ext fun f => ?_
        change x (algebraMap ℂ[X] R f) = (evB (S := S) (p := pR S R) x) (polyB S (pR S R) f)
        rw [evB_apply, polyB_apply, eval_algebraMap_poly (S := S)]
      · change x r = ((c : modAlg S (pR S R)) : AffPt R → ℂ) x
        rw [hr]
    obtain ⟨a, ha⟩ := mem_range_of_isIntegral S hinj (hint.tower_top (A := A))
    refine ⟨a, Subtype.ext (Subtype.ext (funext fun x => ?_))⟩
    change x (algebraMap A R a) = _
    rw [ha, hr]

end curve

end Artin

end StableAdams.EtaleHomotopyType
