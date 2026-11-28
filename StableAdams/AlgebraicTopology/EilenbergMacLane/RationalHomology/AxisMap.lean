module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Primitive
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem push_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    push (f ≫ g) n = push f n ≫ push g n :=
  Functor.map_comp _ _ _

theorem push_id (X : TopCat.{0}) (n : ℕ) : push (𝟙 X) n = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ _

theorem push_const_zero {X Y : TopCat.{0}} (y : Y) (n : ℕ) (hn : n ≠ 0) :
    push (TopCat.ofHom (ContinuousMap.const X y)) n = 0 := by
  let f : X ⟶ TopCat.of PUnit.{1} := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let g : TopCat.of PUnit.{1} ⟶ Y := TopCat.ofHom (ContinuousMap.const PUnit y)
  have h : TopCat.ofHom (ContinuousMap.const X y) = f ≫ g := rfl
  have hz := isZero_singularHomologyFunctor_of_contractibleSpace QObj
    (TopCat.of PUnit.{1}) hn
  rw [h, push_comp, hz.eq_zero_of_tgt (push f n)]
  erw [zero_comp]

def axisMap {X : Type} [TopologicalSpace X] (e : X) (n : ℕ) :
    (HQ (TopCat.of X) n × HQ (TopCat.of X) n) →ₗ[ℚ]
      HQ (TopCat.of X ⊗ TopCat.of X) n :=
  LinearMap.coprod (push (axisLeft e) n).hom (push (axisRight e) n).hom

theorem axisMap_injective {X : Type} [TopologicalSpace X] (e : X)
    (n : ℕ) (hn : n ≠ 0) : Function.Injective (axisMap e n) := by
  have hl : push (axisLeft e) n ≫ push (fst (TopCat.of X) (TopCat.of X)) n = 𝟙 _ := by
    rw [← push_comp]
    exact push_id _ n
  have hr : push (axisRight e) n ≫ push (fst (TopCat.of X) (TopCat.of X)) n = 0 := by
    rw [← push_comp]
    exact push_const_zero (X := TopCat.of X) (Y := TopCat.of X) e n hn
  have hl' : push (axisLeft e) n ≫ push (snd (TopCat.of X) (TopCat.of X)) n = 0 := by
    rw [← push_comp]
    exact push_const_zero (X := TopCat.of X) (Y := TopCat.of X) e n hn
  have hr' : push (axisRight e) n ≫ push (snd (TopCat.of X) (TopCat.of X)) n = 𝟙 _ := by
    rw [← push_comp]
    exact push_id _ n
  have hfst (a b : HQ (TopCat.of X) n) :
      push (fst (TopCat.of X) (TopCat.of X)) n (axisMap e n (a,b)) = a := by
    change (push (fst (TopCat.of X) (TopCat.of X)) n).hom
      ((push (axisLeft e) n).hom a + (push (axisRight e) n).hom b) = a
    rw [map_add]
    exact (congrArg₂ (· + ·) (ConcreteCategory.congr_hom hl a)
      (ConcreteCategory.congr_hom hr b)).trans (add_zero a)
  have hsnd (a b : HQ (TopCat.of X) n) :
      push (snd (TopCat.of X) (TopCat.of X)) n (axisMap e n (a,b)) = b := by
    change (push (snd (TopCat.of X) (TopCat.of X)) n).hom
      ((push (axisLeft e) n).hom a + (push (axisRight e) n).hom b) = b
    rw [map_add]
    exact (congrArg₂ (· + ·) (ConcreteCategory.congr_hom hl' a)
      (ConcreteCategory.congr_hom hr' b)).trans (zero_add b)
  intro a b hab
  apply Prod.ext
  · exact (hfst a.1 a.2).symm.trans
      ((congrArg (fun z => push (fst (TopCat.of X) (TopCat.of X)) n z) hab).trans (hfst b.1 b.2))
  · exact (hsnd a.1 a.2).symm.trans
      ((congrArg (fun z => push (snd (TopCat.of X) (TopCat.of X)) n z) hab).trans (hsnd b.1 b.2))

theorem product_finite_rank (X : TopCat.{0})
    (hfin : ∀ p, Module.Finite ℚ (HQ X p)) (n : ℕ) :
    Module.Finite ℚ (HQ (X ⊗ X) n) ∧
      Module.finrank ℚ (HQ (X ⊗ X) n) =
        ∑ x ∈ Finset.antidiagonal n, Module.finrank ℚ (HQ X x.1) * Module.finrank ℚ (HQ X x.2) := by
  letI : ∀ p, Module.Finite ℚ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) p).obj QObj).obj X) := hfin
  let e : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (QObj ⊗ QObj)).obj (X ⊗ X)) ≃ₗ[ℚ] HQ (X ⊗ X) n :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) n).mapIso
    (coefficientIso (X ⊗ X))).toLinearEquiv
  have hf : Module.Finite ℚ
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (QObj ⊗ QObj)).obj (X ⊗ X)) :=
    inferInstance
  letI := hf
  refine ⟨Module.Finite.equiv e, ?_⟩
  exact e.finrank_eq.symm.trans (TopCat.finrank_singularHomology_tensor X X QObj QObj n)

theorem axisMap_surjective {X : Type} [TopologicalSpace X] (e : X) (n : ℕ) (hn : 0 < n)
    (hfin : ∀ p, Module.Finite ℚ (HQ (TopCat.of X) p))
    (h0 : Module.finrank ℚ (HQ (TopCat.of X) 0) = 1)
    (hlow : ∀ p, 0 < p → p < n → Module.finrank ℚ (HQ (TopCat.of X) p) = 0) :
    Function.Surjective (axisMap e n) := by
  letI := hfin n
  obtain ⟨hf, hr⟩ := product_finite_rank (TopCat.of X) hfin n
  letI := hf
  have he : Module.finrank ℚ (HQ (TopCat.of X ⊗ TopCat.of X) n) =
      Module.finrank ℚ (HQ (TopCat.of X) n) + Module.finrank ℚ (HQ (TopCat.of X) n) := by
    rw [hr, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [Finset.sum_eq_add 0 n (by omega)]
    · rw [h0, Nat.sub_zero, Nat.sub_self, h0, one_mul, mul_one]
    · intro c hc hne
      have hc' := Finset.mem_range.1 hc
      rw [hlow c (by omega) (by omega), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [Module.finrank_prod, he])).mp (axisMap_injective e n hn.ne')

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
