module

public import Mathlib.RingTheory.Etale.Finite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Nilpotent invariance of finite étale algebras: essential surjectivity

Let `R` be a commutative ring (universe `u`) and `I` a nilpotent ideal. Every finite étale
`R ⧸ I`-algebra `Ā` lifts. Choose a submersive presentation `P̄` of relative dimension `0`
(`Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero`), with relations `r̄ⱼ`, and lift the
relations coefficientwise to `rⱼ ∈ R[X]`. Put `A = R[X] ⧸ (rⱼ)`.

* `liftθ : A →ₐ[R] Ā` (`Xᵢ ↦ P̄.val i`) is surjective with kernel `I · A` (`ker_liftθ_le`,
  `le_ker_liftθ`), which is nilpotent;
* the naive presentation of `A` is submersive: its Jacobian maps to the unit `P̄.jacobian`, and
  units lift along surjections with nilpotent kernel (`isUnit_of_map`). Hence `A` is étale over
  `R`;
* `A` is integral over `R` (integral equations lift, and kernel elements are nilpotent) and of
  finite type, hence module-finite;
* `(R ⧸ I) ⊗[R] A ≃ₐ[R ⧸ I] Ā` (`baseChangeEquiv`).

**`baseChange_essSurj`**: the pinned base-change functor
`FiniteEtale.baseChange.{u, u} R (R ⧸ I)` is essentially surjective.
-/

noncomputable section

open CategoryTheory TensorProduct MvPolynomial

universe u

namespace StableAdams.EtaleHomotopyType

namespace Artin

open CommAlgCat

/-- **Units lift along surjections with nilpotent kernel.** -/
lemma isUnit_of_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Surjective f) (hk : IsNilpotent (RingHom.ker f)) {x : A} (hx : IsUnit (f x)) :
    IsUnit x := by
  obtain ⟨y, hy⟩ := hf ↑hx.unit⁻¹
  have h1 : x * y - 1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker, map_sub, map_mul, hy, map_one, IsUnit.mul_val_inv, sub_self]
  obtain ⟨n, hn⟩ := hk
  have hnil : IsNilpotent (x * y - 1) := ⟨n, by
    have := Ideal.pow_mem_pow h1 n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
    exact this⟩
  have hu : IsUnit (1 + (x * y - 1)) := hnil.isUnit_one_add
  rw [add_sub_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

variable {R : Type u} [CommRing R] {I : Ideal R} (hI : IsNilpotent I)

section lift

variable {Ā : Type u} [CommRing Ā] [Algebra (R ⧸ I) Ā] [Algebra R Ā] [IsScalarTower R (R ⧸ I) Ā]
  {ι σ : Type} [Finite σ] (P : Algebra.SubmersivePresentation (R ⧸ I) Ā ι σ)

/-- The lifted relations. -/
def liftRel (j : σ) : MvPolynomial ι R :=
  (MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (P.relation j)).choose

omit [Algebra R Ā] [IsScalarTower R (R ⧸ I) Ā] in
lemma map_liftRel (j : σ) : MvPolynomial.map (Ideal.Quotient.mk I) (liftRel P j) = P.relation j :=
  (MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (P.relation j)).choose_spec

/-- **The lifted algebra** `R[X] ⧸ (rⱼ)`. -/
abbrev LiftAlg := MvPolynomial ι R ⧸ Ideal.span (Set.range (liftRel P))

/-- `R[X] ⟶ Ā`, `Xᵢ ↦ P̄.val i`. -/
def θ₀ : MvPolynomial ι R →ₐ[R] Ā := MvPolynomial.aeval P.val

lemma θ₀_apply (p : MvPolynomial ι R) :
    θ₀ P p = MvPolynomial.aeval P.val (MvPolynomial.map (Ideal.Quotient.mk I) p) := by
  rw [← Ideal.Quotient.algebraMap_eq, MvPolynomial.aeval_map_algebraMap]
  rfl

/-- **The comparison map** `A ⟶ Ā`. -/
def liftθ : LiftAlg P →ₐ[R] Ā :=
  Ideal.Quotient.liftₐ _ (θ₀ P) fun a ha => by
    refine (Ideal.span_le (I := RingHom.ker (θ₀ P))).2 ?_ ha
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rw [θ₀_apply, map_liftRel]
    exact P.aeval_val_relation j

lemma liftθ_mk (p : MvPolynomial ι R) : liftθ P (Ideal.Quotient.mk _ p) = θ₀ P p := rfl

lemma liftθ_surjective : Function.Surjective (liftθ P) := by
  intro a
  obtain ⟨q, rfl⟩ := P.toGenerators.aeval_val_surjective a
  obtain ⟨p, rfl⟩ := MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q
  exact ⟨Ideal.Quotient.mk _ p, by rw [liftθ_mk, θ₀_apply]⟩

lemma le_ker_liftθ :
    I.map (algebraMap R (LiftAlg P)) ≤ RingHom.ker (liftθ P : LiftAlg P →+* Ā) := by
  rw [Ideal.map_le_iff_le_comap]
  intro i hi
  rw [Ideal.mem_comap, RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.commutes,
    IsScalarTower.algebraMap_apply R (R ⧸ I) Ā, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem.2 hi, map_zero]

lemma ker_liftθ_le :
    RingHom.ker (liftθ P : LiftAlg P →+* Ā) ≤ I.map (algebraMap R (LiftAlg P)) := by
  classical
  have := Fintype.ofFinite σ
  intro x hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.mem_ker, AlgHom.coe_toRingHom, liftθ_mk, θ₀_apply] at hx
  have hmem : MvPolynomial.map (Ideal.Quotient.mk I) p ∈ Ideal.span (Set.range P.relation) := by
    rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker]
    exact hx
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  choose c' hc' using fun j =>
    MvPolynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (c j)
  set d := p - ∑ j, c' j * liftRel P j
  have hd : d ∈ I.map (C : R →+* MvPolynomial ι R) := by
    rw [MvPolynomial.mem_map_C_iff]
    intro m
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← MvPolynomial.coeff_map]
    have : MvPolynomial.map (Ideal.Quotient.mk I) d = 0 := by
      simp only [d, map_sub, map_sum, map_mul, hc', map_liftRel]
      rw [hc, sub_self]
    rw [this]
    rfl
  have hsum : Ideal.Quotient.mk (Ideal.span (Set.range (liftRel P)))
      (∑ j, c' j * liftRel P j) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hp : p = d + ∑ j, c' j * liftRel P j := by simp [d]
  rw [hp, map_add, hsum, add_zero]
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span (Set.range (liftRel P)))) hd
  rwa [Ideal.map_map] at this

lemma ker_liftθ :
    RingHom.ker (liftθ P : LiftAlg P →+* Ā) = I.map (algebraMap R (LiftAlg P)) :=
  le_antisymm (ker_liftθ_le P) (le_ker_liftθ P)

include hI in
lemma isNilpotent_ker_liftθ : IsNilpotent (RingHom.ker (liftθ P : LiftAlg P →+* Ā)) := by
  obtain ⟨n, hn⟩ := hI
  refine ⟨n, ?_⟩
  rw [ker_liftθ, ← Ideal.map_pow, hn]
  exact Ideal.map_bot

/-- The naive presentation of the lifted algebra. -/
abbrev liftPre : Algebra.PreSubmersivePresentation R (LiftAlg P) ι σ :=
  Algebra.PreSubmersivePresentation.naive (v := liftRel P) P.map P.map_inj

lemma liftθ_jacobian :
    liftθ P (liftPre P).jacobian = P.jacobian := by
  classical
  have := Fintype.ofFinite σ
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
    Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply]
  change liftθ P (Ideal.Quotient.mk _ _) = _
  rw [liftθ_mk, θ₀_apply, RingHom.map_det]
  have hM : (MvPolynomial.map (Ideal.Quotient.mk I) : MvPolynomial ι R →+* _).mapMatrix
      (liftPre P).jacobiMatrix = P.toPreSubmersivePresentation.jacobiMatrix := by
    refine Matrix.ext fun i j => ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply,
      Algebra.PreSubmersivePresentation.jacobiMatrix_naive, ← MvPolynomial.pderiv_map,
      map_liftRel, P.toPreSubmersivePresentation.jacobiMatrix_apply]
  rw [hM]

include hI in
lemma isUnit_liftPre_jacobian : IsUnit (liftPre P).jacobian :=
  isUnit_of_map (liftθ P : LiftAlg P →+* Ā) (liftθ_surjective P) (isNilpotent_ker_liftθ hI P)
    (by rw [AlgHom.coe_toRingHom, liftθ_jacobian]; exact P.jacobian_isUnit)

/-- **The lifted submersive presentation.** -/
def liftPres : Algebra.SubmersivePresentation R (LiftAlg P) ι σ :=
  { liftPre P with jacobian_isUnit := isUnit_liftPre_jacobian hI P }

include hI in
lemma etale_liftAlg [Finite ι] (hd : P.dimension = 0) : Algebra.Etale R (LiftAlg P) := by
  rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero]
  exact (liftPres hI P).isStandardSmoothOfRelativeDimension hd

include hI in
lemma finite_liftAlg [Finite ι] [Module.Finite (R ⧸ I) Ā] : Module.Finite R (LiftAlg P) := by
  have hint : Algebra.IsIntegral R (LiftAlg P) := ⟨fun a => by
    by_cases hnt : Nontrivial (R ⧸ I)
    swap
    · rw [not_nontrivial_iff_subsingleton] at hnt
      have h1 : (1 : R) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 (Subsingleton.elim _ _)
      obtain ⟨n, hn⟩ := hI
      have : (1 : R) = 0 := by
        have := Ideal.pow_mem_pow h1 n
        rwa [one_pow, hn, Ideal.zero_eq_bot, Ideal.mem_bot] at this
      have hA : Subsingleton (LiftAlg P) := by
        refine ⟨fun x y => ?_⟩
        have h01 : (1 : LiftAlg P) = 0 := by rw [← map_one (algebraMap R (LiftAlg P)), this, map_zero]
        rw [← one_mul x, ← one_mul y, h01, zero_mul, zero_mul]
      rw [Subsingleton.elim a 0]
      exact isIntegral_zero
    have ha : IsIntegral (R ⧸ I) (liftθ P a) := Algebra.IsIntegral.isIntegral (R := R ⧸ I) _
    obtain ⟨q, hqm, hq⟩ := ha
    obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective q) hqm
    have h0 : liftθ P (Polynomial.aeval a q') = 0 := by
      rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_map_algebraMap (R ⧸ I),
        Ideal.Quotient.algebraMap_eq, hq'map]
      exact hq
    obtain ⟨n, hn⟩ := isNilpotent_ker_liftθ hI P
    have hmem := Ideal.pow_mem_pow (show Polynomial.aeval a q' ∈ RingHom.ker
      (liftθ P : LiftAlg P →+* Ā) from h0) n
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, ← map_pow] at hmem
    exact ⟨q' ^ n, hq'm.pow n, by rw [← Polynomial.aeval_def]; exact hmem⟩⟩
  exact Algebra.IsIntegral.finite

/-- **The base change of the lift is `Ā`.** -/
def baseChangeEquiv : (R ⧸ I) ⊗[R] LiftAlg P ≃ₐ[R ⧸ I] Ā :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (LiftAlg P) I).symm.trans
    (AlgEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      ((Ideal.quotientEquivAlgOfEq R (ker_liftθ P).symm).trans
        (Ideal.quotientKerAlgEquivOfSurjective (liftθ_surjective P))))

end lift

include hI in
/-- **Essential surjectivity of base change along a nilpotent thickening** (objects in universe
`u`, the universe of `R`; `max u u = u`). -/
theorem baseChange_essSurj : (FiniteEtale.baseChange.{u, u} R (R ⧸ I)).EssSurj where
  mem_essImage Ā := by
    have hét : Algebra.Etale (R ⧸ I) Ā.obj := Ā.property.2
    rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero] at hét
    obtain ⟨ι, σ, _, _, P, hP⟩ := hét.out
    let : Algebra R Ā.obj := Algebra.compHom Ā.obj (Ideal.Quotient.mk I)
    have : IsScalarTower R (R ⧸ I) Ā.obj := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := etale_liftAlg hI P hP
    have := finite_liftAlg hI P
    exact ⟨FiniteEtale.of R (LiftAlg P), ⟨FiniteEtale.isoMk (baseChangeEquiv P)⟩⟩

end Artin

end StableAdams.EtaleHomotopyType
