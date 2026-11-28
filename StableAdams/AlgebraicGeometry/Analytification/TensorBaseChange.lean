/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPoints
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
public import StableAdams.Topology.Sheaves.ConstantSheaf.SingularComparisonPullback
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
import StableAdams.Topology.Sheaves.ConstantSheaf.SingularVanishing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of complex points along a tensor product

Let `R → A` and `R → B` be complex algebras over `R`. The complex points form the square
```
AffPt(B ⊗_R A) --α--> AffPt A
      |β'                |β
    AffPt B -----ψ----> AffPt R
```
* `tensorSq`: it commutes;
* **`bcFib_bijective_tensorSq`**: its fibre reindexing is bijective. A complex point of `B ⊗_R A` over `y ∈ AffPt B`
  is the same as a complex point of `A` over the image of `y` in `AffPt R`.
* **`isIso_bc_tensorSq`**: when `A` is finite over `R` and `R` is of finite type, the FA-B base-change morphism of
  this square is an isomorphism for every abelian sheaf.
* **`pullTop_eq_zero_of_tensor`**: a class of `β_* F` on `AffPt R` dies along `AffPt B ⟶ AffPt R` as soon as the
  corresponding class on `AffPt A` dies along `AffPt(B ⊗_R A) ⟶ AffPt A` (`pullTop_eq_zero_of_bc`).

* **`pullTop_const_eq_zero_of_tensor`**: for the constant sheaf `k`, the condition is the vanishing of the pulled-back
  singular class.

This is the étale-neighbourhood transport of finite-pushforward classes: the killing of a finite-pushforward class
on an étale neighbourhood of the base reduces to the killing of the class on the finite cover along its base change.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R A B : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra R A] [Algebra R B] [IsScalarTower ℂ R A] [IsScalarTower ℂ R B]

/-- `A ⟶ B ⊗_R A`. -/
abbrev tensorRight : A →ₐ[ℂ] B ⊗[R] A :=
  (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := A)).restrictScalars ℂ

/-- `B ⟶ B ⊗_R A`. -/
abbrev tensorLeft : B →ₐ[ℂ] B ⊗[R] A :=
  (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := B) (B := A)).restrictScalars ℂ

/-- **The tensor square of complex points commutes.** -/
lemma tensorSq : ptHom (tensorLeft (R := R) (A := A) (B := B)) ≫ ptHom (IsScalarTower.toAlgHom ℂ R B) =
    ptHom (tensorRight (R := R) (A := A) (B := B)) ≫ ptHom (IsScalarTower.toAlgHom ℂ R A) := by
  ext χ r
  change χ (algebraMap R B r ⊗ₜ[R] (1 : A)) = χ ((1 : B) ⊗ₜ[R] algebraMap R A r)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

omit [Algebra ℂ A] [IsScalarTower ℂ R A] in
/-- Two complex points of `B ⊗_R A` agreeing on both factors are equal. -/
lemma tensor_point_ext {χ₁ χ₂ : AffPt (B ⊗[R] A)}
    (hB : ∀ b : B, χ₁ (b ⊗ₜ[R] (1 : A)) = χ₂ (b ⊗ₜ[R] (1 : A)))
    (hA : ∀ a : A, χ₁ ((1 : B) ⊗ₜ[R] a) = χ₂ ((1 : B) ⊗ₜ[R] a)) : χ₁ = χ₂ := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul b a =>
    have : b ⊗ₜ[R] a = (b ⊗ₜ[R] (1 : A)) * ((1 : B) ⊗ₜ[R] a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [this, map_mul, map_mul, hB, hA]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The ring map `B ⊗_R A ⟶ ℂ` with prescribed compatible factors. -/
def tensorLift (y : AffPt B) (a : AffPt A) (h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r)) :
    B ⊗[R] A →+* ℂ :=
  letI : Algebra R ℂ := ((y : B →+* ℂ).comp (algebraMap R B)).toAlgebra
  (Algebra.TensorProduct.lift ({ (y : B →+* ℂ) with commutes' := fun _ => rfl } : B →ₐ[R] ℂ)
    ({ (a : A →+* ℂ) with commutes' := fun r => h r } : A →ₐ[R] ℂ) (fun _ _ => Commute.all _ _)).toRingHom

omit [Algebra ℂ R] [IsScalarTower ℂ R A] [IsScalarTower ℂ R B] in
lemma tensorLift_tmul (y : AffPt B) (a : AffPt A) (h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r))
    (b : B) (x : A) : tensorLift y a h (b ⊗ₜ[R] x) = y b * a x := by
  let _ : Algebra R ℂ := ((y : B →+* ℂ).comp (algebraMap R B)).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ b x

/-- The complex point of `B ⊗_R A` with prescribed compatible factors. -/
def tensorPoint (y : AffPt B) (a : AffPt A)
    (h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r)) : AffPt (B ⊗[R] A) :=
  { tensorLift y a h with
    commutes' := fun c => by
      change tensorLift y a h (algebraMap ℂ B c ⊗ₜ[R] (1 : A)) = c
      rw [tensorLift_tmul, map_one, mul_one]
      exact y.commutes c }

omit [IsScalarTower ℂ R A] in
lemma tensorPoint_left (y : AffPt B) (a : AffPt A) (h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r))
    (b : B) : tensorPoint y a h (b ⊗ₜ[R] (1 : A)) = y b := by
  change tensorLift y a h (b ⊗ₜ[R] (1 : A)) = y b
  rw [tensorLift_tmul, map_one, mul_one]

omit [IsScalarTower ℂ R A] in
lemma tensorPoint_right (y : AffPt B) (a : AffPt A) (h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r))
    (x : A) : tensorPoint y a h ((1 : B) ⊗ₜ[R] x) = a x := by
  change tensorLift y a h ((1 : B) ⊗ₜ[R] x) = a x
  rw [tensorLift_tmul, map_one, one_mul]

/-- **The fibre reindexing of the tensor square is bijective.** -/
theorem bcFib_bijective_tensorSq (y : AffPt B) :
    Function.Bijective (bcFib (tensorSq (R := R) (A := A) (B := B)) y) := by
  constructor
  · intro u v huv
    apply Subtype.ext
    apply tensor_point_ext
    · intro b
      have h1 := congrArg (fun χ : AffPt B => χ b) (u.2.trans v.2.symm)
      exact h1
    · intro a
      have h2 := congrArg (fun z => (z.1 : AffPt A) a) huv
      exact h2
  · rintro ⟨a, ha⟩
    have h : ∀ r : R, a (algebraMap R A r) = y (algebraMap R B r) := fun r =>
      congrArg (fun χ : AffPt R => χ r) ha
    refine ⟨⟨tensorPoint y a h, ?_⟩, ?_⟩
    · ext b
      exact tensorPoint_left y a h b
    · apply Subtype.ext
      ext x
      exact tensorPoint_right y a h x


variable [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ B] [Module.Finite R A]

lemma isFiniteClosed_ptHom_tower : IsFiniteClosed (ptHom (IsScalarTower.toAlgHom ℂ R A)) :=
  isFiniteClosed_comapHom (IsScalarTower.toAlgHom ℂ R A)
    (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite R A))

omit [Algebra ℂ A] [IsScalarTower ℂ R A] [Algebra.FiniteType ℂ R] in
lemma isFiniteClosed_ptHom_tensorLeft : IsFiniteClosed (ptHom (tensorLeft (R := R) (A := A) (B := B))) :=
  isFiniteClosed_comapHom (tensorLeft (R := R) (A := A) (B := B))
    (RingHom.finite_algebraMap.2 (inferInstance : Module.Finite B (B ⊗[R] A)))

/-- **The base change of complex points along a tensor product is an isomorphism.** -/
theorem isIso_bc_tensorSq (F : OSh (TopCat.of (AffPt A))) :
    IsIso ((bc (tensorSq (R := R) (A := A) (B := B))).app F) :=
  isIso_bc_app (tensorSq (R := R) (A := A) (B := B)) (isFiniteClosed_ptHom_tower (R := R) (A := A))
    (isFiniteClosed_ptHom_tensorLeft (R := R) (A := A) (B := B)) (bcFib_bijective_tensorSq) F

/-- **A finite-pushforward class dies along `AffPt B ⟶ AffPt R` once its class on the finite cover dies along
`AffPt(B ⊗_R A) ⟶ AffPt A`.** -/
theorem pullTop_eq_zero_of_tensor (F : OSh (TopCat.of (AffPt A))) {n : ℕ}
    (x : Ext.{0} (topFree (TopCat.of (AffPt R))) ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj F) n)
    (h : pullTop (ptHom (tensorRight (R := R) (A := A) (B := B)))
      (anExtEquiv _ (isFiniteClosed_ptHom_tower (R := R) (A := A)) F n x) = 0) :
    pullTop (ptHom (IsScalarTower.toAlgHom ℂ R B)) x = 0 := by
  have := isIso_bc_tensorSq (R := R) (A := A) (B := B) F
  exact pullTop_eq_zero_of_bc (tensorSq (R := R) (A := A) (B := B)) (isFiniteClosed_ptHom_tower (R := R) (A := A))
    (isFiniteClosed_ptHom_tensorLeft (R := R) (A := A) (B := B)) F x h


/-- **Constant coefficients**: a class of `β_* k` on `AffPt R` dies along `AffPt B ⟶ AffPt R` as soon as the singular
class on `AffPt A` of its finite-pushforward counterpart dies along `AffPt(B ⊗_R A) ⟶ AffPt A` (cp-ConstPullTop
`pullTop_const_eq_zero_iff`). -/
theorem pullTop_const_eq_zero_of_tensor (k : Type) [Field k] [Algebra.FiniteType ℂ A]
    [Algebra.FiniteType ℂ (B ⊗[R] A)] {n : ℕ}
    (x : Ext.{0} (topFree (TopCat.of (AffPt R))) ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj (kX k A)) (n + 1))
    (h : ConstCoh.Hmap k (TopCat.toSSet.map (restrMap (ptHom (tensorRight (R := R) (A := A) (B := B))) ⊤)) (n + 1)
      (affPtConstExtEquivSucc k ⊤ n (anExtEquiv _ (isFiniteClosed_ptHom_tower (R := R) (A := A)) (kX k A) (n + 1) x))
        = 0) :
    pullTop (ptHom (IsScalarTower.toAlgHom ℂ R B)) x = 0 :=
  pullTop_eq_zero_of_tensor (R := R) (A := A) (B := B) (kX k A) x
    ((pullTop_const_eq_zero_iff k (ptHom (tensorRight (R := R) (A := A) (B := B))) n _).2 h)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
