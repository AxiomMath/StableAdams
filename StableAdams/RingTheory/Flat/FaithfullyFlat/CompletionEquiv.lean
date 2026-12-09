module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Faithful flatness of local maps from their Taylor quotients

* `flat_of_flat_of_faithfullyFlat`: for `R → A → B` with `B` faithfully flat over `A` and flat over `R`,
  `A` is flat over `R`;
* `completionRingEquiv`: a local map of local rings inducing bijections `R ⧸ m_R^k → A ⧸ m_A^k` for every
  `k` induces an `R`-linear isomorphism of the adic completions;
* `faithfullyFlat_of_bijective_quotientMap`: for Noetherian local `R`, `A` and a local `R`-algebra `A`
  such that every `R ⧸ m_R^k → A ⧸ m_A^k` is bijective, `A` is faithfully flat over `R`.
-/

open TensorProduct IsLocalRing AdicCompletion

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.GermAlgebra

section Descent

variable (R A B : Type*) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra A B]
  [Algebra R B] [IsScalarTower R A B]

/-- **Flatness descends along a faithfully flat extension.** -/
theorem flat_of_flat_of_faithfullyFlat [Module.FaithfullyFlat A B] [Module.Flat R B] :
    Module.Flat R A := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  intro N P _ _ _ _ f hf
  change Function.Injective (f.baseChange A)
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A B (f.baseChange A)]
  have e : ∀ x, AlgebraTensorModule.cancelBaseChange R A B B P ((f.baseChange A).lTensor B x) =
      f.lTensor B (AlgebraTensorModule.cancelBaseChange R A B B N x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b m =>
      induction m using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul a k => simp [AlgebraTensorModule.cancelBaseChange_tmul]
  intro x y hxy
  have h1 := congrArg (AlgebraTensorModule.cancelBaseChange R A B B P) hxy
  rw [e, e] at h1
  exact (AlgebraTensorModule.cancelBaseChange R A B B N).injective
    (Module.Flat.lTensor_preserves_injective_linearMap f hf h1)

end Descent

section Completion

variable {R A : Type*} [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [Algebra R A]
  [IsLocalHom (algebraMap R A)]

lemma maximalIdeal_pow_le_comap (k : ℕ) :
    maximalIdeal R ^ k ≤ (maximalIdeal A ^ k).comap (algebraMap R A) :=
  (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.1 (map_maximalIdeal_le (algebraMap R A))) k).trans
    (Ideal.le_comap_pow _ k)

/-- The level map `R ⧸ m_R^k → A ⧸ m_A^k`. -/
abbrev levelMap (R A : Type*) [CommRing R] [CommRing A] [IsLocalRing R] [IsLocalRing A] [Algebra R A]
    [IsLocalHom (algebraMap R A)] (k : ℕ) : R ⧸ maximalIdeal R ^ k →+* A ⧸ maximalIdeal A ^ k :=
  Ideal.quotientMap _ (algebraMap R A) (maximalIdeal_pow_le_comap k)

lemma levelMap_mk (k : ℕ) (r : R) :
    levelMap R A k (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (algebraMap R A r) := rfl

variable (hb : ∀ k, Function.Bijective (levelMap R A k))
include hb

/-- The level isomorphisms. -/
def levelEquiv (k : ℕ) : R ⧸ maximalIdeal R ^ k ≃+* A ⧸ maximalIdeal A ^ k :=
  RingEquiv.ofBijective (levelMap R A k) (hb k)

omit hb in
lemma factorPow_evalₐ' {S : Type*} [CommRing S] (I : Ideal S) {k l : ℕ} (hkl : k ≤ l)
    (x : AdicCompletion I S) :
    Ideal.Quotient.factorPow I hkl (evalₐ I l x) = evalₐ I k x := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I S x
  rw [evalₐ_mk, evalₐ_mk]
  change Ideal.Quotient.mk (I ^ k) (x.val l) = _
  exact Ideal.mk_eq_mk I hkl x

omit hb in
lemma levelMap_factorPow {k l : ℕ} (hkl : k ≤ l) (x : R ⧸ maximalIdeal R ^ l) :
    Ideal.Quotient.factorPow (maximalIdeal A) hkl (levelMap R A l x) =
      levelMap R A k (Ideal.Quotient.factorPow (maximalIdeal R) hkl x) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

omit hb in
lemma completionMap_compat {k l : ℕ} (hkl : k ≤ l) :
    (Ideal.Quotient.factorPow (maximalIdeal A) hkl).comp
        ((levelMap R A l).comp (evalₐ (maximalIdeal R) l : AdicCompletion (maximalIdeal R) R →+* _)) =
      (levelMap R A k).comp (evalₐ (maximalIdeal R) k : AdicCompletion (maximalIdeal R) R →+* _) := by
  ext x
  change Ideal.Quotient.factorPow (maximalIdeal A) hkl (levelMap R A l (evalₐ _ l x)) =
    levelMap R A k (evalₐ _ k x)
  rw [levelMap_factorPow, factorPow_evalₐ']

omit hb in
variable (R A) in
/-- The completion map `R̂ → Â`. -/
def completionMap :
    AdicCompletion (maximalIdeal R) R →+* AdicCompletion (maximalIdeal A) A :=
  AdicCompletion.liftRingHom (maximalIdeal A)
    (fun k => (levelMap R A k).comp (evalₐ (maximalIdeal R) k : AdicCompletion (maximalIdeal R) R →+* _))
    (fun hkl => completionMap_compat hkl)

omit hb in
lemma evalₐ_completionMap (k : ℕ) (x : AdicCompletion (maximalIdeal R) R) :
    evalₐ (maximalIdeal A) k (completionMap R A x) = levelMap R A k (evalₐ (maximalIdeal R) k x) := by
  exact evalₐ_liftRingHom _ _ (fun hkl => completionMap_compat hkl) k x

lemma completionInv_compat {k l : ℕ} (hkl : k ≤ l) :
    (Ideal.Quotient.factorPow (maximalIdeal R) hkl).comp
        (((levelEquiv hb l).symm : A ⧸ maximalIdeal A ^ l →+* _).comp
          (evalₐ (maximalIdeal A) l : AdicCompletion (maximalIdeal A) A →+* _)) =
      ((levelEquiv hb k).symm : A ⧸ maximalIdeal A ^ k →+* _).comp
          (evalₐ (maximalIdeal A) k : AdicCompletion (maximalIdeal A) A →+* _) := by
  ext x
  change Ideal.Quotient.factorPow (maximalIdeal R) hkl ((levelEquiv hb l).symm (evalₐ _ l x)) =
    (levelEquiv hb k).symm (evalₐ _ k x)
  apply (levelEquiv hb k).injective
  rw [RingEquiv.apply_symm_apply]
  change levelMap R A k _ = _
  rw [← levelMap_factorPow]
  change Ideal.Quotient.factorPow (maximalIdeal A) hkl
    ((levelEquiv hb l) ((levelEquiv hb l).symm (evalₐ _ l x))) = _
  rw [RingEquiv.apply_symm_apply, factorPow_evalₐ']

/-- The inverse completion map `Â → R̂`. -/
def completionInv : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal R) R :=
  AdicCompletion.liftRingHom (maximalIdeal R)
    (fun k => ((levelEquiv hb k).symm : A ⧸ maximalIdeal A ^ k →+* _).comp
      (evalₐ (maximalIdeal A) k : AdicCompletion (maximalIdeal A) A →+* _))
    (fun hkl => completionInv_compat hb hkl)

lemma evalₐ_completionInv (k : ℕ) (x : AdicCompletion (maximalIdeal A) A) :
    evalₐ (maximalIdeal R) k (completionInv hb x) = (levelEquiv hb k).symm (evalₐ (maximalIdeal A) k x) := by
  exact evalₐ_liftRingHom _ _ (fun hkl => completionInv_compat hb hkl) k x

/-- **The completion isomorphism** `R̂ ≃+* Â`. -/
def completionRingEquiv : AdicCompletion (maximalIdeal R) R ≃+* AdicCompletion (maximalIdeal A) A where
  toFun := completionMap R A
  invFun := completionInv hb
  left_inv x := ext_evalₐ fun k => by
    rw [evalₐ_completionInv, evalₐ_completionMap]
    exact (levelEquiv hb k).symm_apply_apply _
  right_inv x := ext_evalₐ fun k => by
    rw [evalₐ_completionMap, evalₐ_completionInv]
    exact (levelEquiv hb k).apply_symm_apply _
  map_mul' := map_mul _
  map_add' := map_add _

omit hb in
lemma completionMap_algebraMap (r : R) :
    completionMap R A (algebraMap R (AdicCompletion (maximalIdeal R) R) r) =
      algebraMap R (AdicCompletion (maximalIdeal A) A) r := by
  refine ext_evalₐ fun k => ?_
  rw [evalₐ_completionMap, AdicCompletion.algebraMap_apply, evalₐ_of]
  rw [IsScalarTower.algebraMap_apply R A (AdicCompletion (maximalIdeal A) A),
    AdicCompletion.algebraMap_apply, evalₐ_of]
  rfl

/-- The completion isomorphism as an `R`-linear equivalence. -/
def completionLinearEquiv :
    AdicCompletion (maximalIdeal R) R ≃ₗ[R] AdicCompletion (maximalIdeal A) A where
  __ := completionRingEquiv hb
  map_smul' r x := by
    change completionMap R A (r • x) = r • completionMap R A x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, completionMap_algebraMap]

/-- **Faithful flatness from the Taylor quotients.** -/
theorem faithfullyFlat_of_bijective_quotientMap [IsNoetherianRing R] [IsNoetherianRing A] :
    Module.FaithfullyFlat R A := by
  have : Module.Flat R (AdicCompletion (maximalIdeal A) A) :=
    Module.Flat.of_linearEquiv (completionLinearEquiv hb).symm
  have : Module.FaithfullyFlat A (AdicCompletion (maximalIdeal A) A) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat R A := flat_of_flat_of_faithfullyFlat R A (AdicCompletion (maximalIdeal A) A)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

end Completion

end StableAdams.AlgebraicPermutativeCategories.GermAlgebra
