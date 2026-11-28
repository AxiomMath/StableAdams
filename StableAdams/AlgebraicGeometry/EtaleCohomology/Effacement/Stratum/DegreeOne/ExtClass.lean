/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.SectionClass
public import StableAdams.Topology.Sheaves.Cohomology.CoresolutionCoefficientNaturality
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Section cohomology of maps of complexes, and injective resolutions as coresolutions

* `cohEquivSecH_cohMap` (generic): the section identification `cohEquivSecH` carries `cohMap φ` to
  `secHMap` of `φ`, in degree one;
* `resη`, `resη_d`, `mono_resη`, `resη_exact`, `res_exact_succ`, `res_flasque` (generic): the
  coresolution data of an arbitrary injective resolution. Its augmentation is a monomorphism, the
  augmented complex is exact, and its terms are flasque.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {X : TopCat.{0}} {R R' : CochainComplex (OSh X) ℕ} (φ : R ⟶ R')

/-- **`cohEquivSecH` carries `cohMap` to `secHMap`.** -/
lemma cohEquivSecH_cohMap (U : Opens X) (x : CoResolution.cohH R (freeOpen U) 1) :
    cohEquivSecH R' U 1 (CoResolution.cohMap φ (freeOpen U) 1 x) =
      secHMap (φ.f 0) (φ.f 1) (φ.f 2) (φ.comm 0 1).symm (φ.comm 1 2).symm U (cohEquivSecH R U 1 x) := by
  induction x using QuotientAddGroup.induction_on with
  | H a =>
    change (QuotientAddGroup.mk (cocycSecEquiv R' U 1 (CoResolution.cocycMap φ (freeOpen U) 1 a)) : secH R' U 1) =
      QuotientAddGroup.mk (secCocycMap (φ.f 1) (φ.f 2) (φ.comm 1 2).symm U (cocycSecEquiv R U 1 a))
    congr 1

variable {Z : OSh X} (I : InjectiveResolution Z)

/-- The augmentation of an injective resolution. -/
abbrev resη : Z ⟶ I.cocomplex.X 0 :=
  (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).inv ≫ I.ι.f 0

lemma resη_d : resη I ≫ I.cocomplex.d 0 1 = 0 := by
  rw [resη, Category.assoc, InjectiveResolution.ι_f_zero_comp_complex_d, comp_zero]

instance mono_resη : Mono (resη I) := by
  rw [resη]; exact mono_comp _ _

lemma resη_exact : (ShortComplex.mk (resη I) (I.cocomplex.d 0 1) (resη_d I)).Exact := by
  refine ShortComplex.exact_of_f_is_kernel _ (IsLimit.ofIsoLimit I.isLimitKernelFork ?_)
  refine Fork.ext (HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z) ?_
  change _ ≫ ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℕ) 0 Z).inv ≫ I.ι.f 0) = I.ι.f 0
  rw [Iso.hom_inv_id_assoc]

lemma res_exact_succ (n : ℕ) : (ShortComplex.mk (I.cocomplex.d n (n + 1)) (I.cocomplex.d (n + 1) (n + 2))
    (HomologicalComplex.d_comp_d _ _ _ _)).Exact := I.exact_succ n

lemma res_flasque (p : ℕ) : TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{0}) (I.cocomplex.X p) := by
  have := I.injective p
  exact isFlasque_of_injective _

end generic

variable (k : Type) [Field k] {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
