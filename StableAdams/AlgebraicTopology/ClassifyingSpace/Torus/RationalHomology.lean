module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
public import Mathlib.Analysis.Complex.Circle
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.RationalHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.Kunneth
import TauCeti.AlgebraicTopology.Singular.Contractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational homology of the selected bar of a torus

For the torus `Tⁿ = Fin n → S¹`, `dim H_m(B_sing Tⁿ; ℚ)` is the number of monomials of degree `m/2`
in `n` variables for even `m`, and `0` for odd `m`, for every `n ≥ 0`. The proof uses
`B_sing Tⁿ⁺¹ ≅ B_sing S¹ × B_sing Tⁿ`, the rational Künneth formula for simplicial sets and the
computation of `H_*(B_sing S¹; ℚ)`; for `n = 0` every level is a point.
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Finset
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- The torus `Fin n → S¹`. -/
abbrev TorusN (n : ℕ) := Fin n → Circle

/-- `Tⁿ⁺¹ ≅ S¹ × Tⁿ`. -/
def torusSuccEquiv (n : ℕ) : TorusN (n + 1) ≃* Circle × TorusN n where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by simp
  map_mul' _ _ := rfl

theorem continuous_torusSuccEquiv (n : ℕ) : Continuous (torusSuccEquiv n) :=
  (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

theorem continuous_torusSuccEquiv_symm (n : ℕ) : Continuous (torusSuccEquiv n).symm := by
  refine continuous_pi fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (continuous_apply j).comp continuous_snd

/-- `B_sing Tⁿ⁺¹ ≅ B_sing S¹ × B_sing Tⁿ`. -/
def torusBarSuccIso (n : ℕ) : singBar (TorusN (n + 1)) ≅ singBar Circle ⊗ singBar (TorusN n) :=
  singBarIsoOfMulEquiv (torusSuccEquiv n) (continuous_torusSuccEquiv n)
    (continuous_torusSuccEquiv_symm n) ≪≫ singBarProdIso

/-- Simplicial sets all of whose simplex sets are singletons are isomorphic. -/
def isoOfSubsingleton (X Y : SSet.{0}) [∀ Δ, Subsingleton (X.obj Δ)] [∀ Δ, Subsingleton (Y.obj Δ)]
    (x : ∀ Δ, X.obj Δ) (y : ∀ Δ, Y.obj Δ) : X ≅ Y :=
  NatIso.ofComponents (fun Δ => Equiv.toIso (equivOfSubsingletonOfSubsingleton (fun _ => y Δ)
    (fun _ => x Δ))) (fun _ => by ext; exact Subsingleton.elim _ _)

/-- Rational homology of isomorphic simplicial sets. -/
def ratHMapIso {X Y : SSet.{0}} (e : X ≅ Y) (n : ℕ) : ratH X n ≅ ratH Y n :=
  (SSet.homologyFunctor ratCoeff n).mapIso e

instance (Δ : SimplexCategoryᵒᵖ) : Subsingleton ((singBar (TorusN 0)).obj Δ) := by
  constructor
  intro a b
  apply (barEvalG (TorusN 0) Δ).injective
  ext t
  exact barLevel_ext _ _ (Subsingleton.elim _ _)

instance (Δ : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{1})).obj Δ) := by
  constructor
  intro a b
  apply (TopCat.toSSetObjEquiv _ Δ).injective
  ext t

/-- The bar of the trivial torus is a point. -/
def torusBarZeroIso : singBar (TorusN 0) ≅ TopCat.toSSet.obj (TopCat.of PUnit.{1}) :=
  isoOfSubsingleton _ _ (fun Δ => (barCat (TorusN 0)).singBase PUnit.unit Δ)
    (fun Δ => (TopCat.toSSetObjEquiv _ Δ).symm (ContinuousMap.const _ PUnit.unit))

theorem finrank_ratH_torusBar_zero (m : ℕ) :
    Module.finrank ℚ (ratH (singBar (TorusN 0)) m) = if m = 0 then 1 else 0 := by
  rw [(ratHMapIso torusBarZeroIso m).toLinearEquiv.finrank_eq]
  have h := ModuleCat.finrank_singularHomology_of_contractibleSpace (k := ℚ) ratCoeff
    (TopCat.of PUnit.{1}) m
  refine h.trans ?_
  simp

/-- The expected ranks: `dim H_m(B Tⁿ; ℚ)`. -/
def torusPoinc (n m : ℕ) : ℕ := if Even m then Nat.multichoose n (m / 2) else 0

theorem torusPoinc_zero (m : ℕ) : torusPoinc 0 m = if m = 0 then 1 else 0 := by
  unfold torusPoinc
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ho
  · rw [ite_eq_left ⟨k, rfl⟩]
    rcases k with _ | k
    · simp
    · rw [show (k + 1 + (k + 1)) / 2 = k + 1 by omega, Nat.multichoose_zero_succ, ite_eq_right (by omega)]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ho), ite_eq_right]
    rintro rfl; exact (Nat.not_even_iff_odd.2 ho) (by decide)

/-- The Künneth recursion for the expected ranks. -/
theorem sum_torusPoinc (n : ℕ) : ∀ m,
    ∑ p ∈ antidiagonal m, (if Even p.1 then 1 else 0) * torusPoinc n p.2 = torusPoinc (n + 1) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp [torusPoinc, Nat.multichoose_zero_right]
    | 1, _ =>
      rw [Nat.sum_antidiagonal_succ]
      simp [torusPoinc]
    | m + 2, ih =>
      rw [Nat.sum_antidiagonal_succ, Nat.sum_antidiagonal_succ]
      have hpar : ∀ p : ℕ × ℕ, (if Even (p.1 + 1 + 1) then 1 else 0) * torusPoinc n p.2 =
          (if Even p.1 then 1 else 0) * torusPoinc n p.2 := fun p => by
        congr 2
        exact propext (by rw [add_assoc, Nat.even_add]; simp)
      simp only [hpar]
      rw [ih m (by omega)]
      simp only [Nat.not_even_one, ite_false, zero_mul, zero_add]
      unfold torusPoinc
      rcases Nat.even_or_odd m with he | ho
      · have he2 : Even (m + 2) := by rw [Nat.even_add]; simp [he]
        rw [ite_eq_left he2, ite_eq_left he2, ite_eq_left he, show (m + 2) / 2 = m / 2 + 1 by omega,
          Nat.multichoose_succ_succ]
        simp
      · have ho2 : ¬ Even (m + 2) := by
          rw [Nat.even_add]; simp [Nat.not_even_iff_odd.2 ho]
        rw [ite_eq_right ho2, ite_eq_right ho2, ite_eq_right (Nat.not_even_iff_odd.2 ho)]
        simp

instance finite_ratH_circleBar (m : ℕ) : Module.Finite ℚ (ratH (singBar Circle) m) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · exact Module.Finite.equiv (circBarHomologyEvenIso j).symm.toLinearEquiv
  · haveI := ModuleCat.subsingleton_of_isZero (isZero_ratH_circleBar_odd j)
    infer_instance

theorem finite_and_finrank_ratH_torusBar (n : ℕ) :
    (∀ m, Module.Finite ℚ (ratH (singBar (TorusN n)) m)) ∧
      ∀ m, Module.finrank ℚ (ratH (singBar (TorusN n)) m) = torusPoinc n m := by
  induction n with
  | zero =>
    refine ⟨fun m => ?_, fun m => by rw [finrank_ratH_torusBar_zero, torusPoinc_zero]⟩
    have : Module.Finite ℚ (ratH (TopCat.toSSet.obj (TopCat.of PUnit.{1})) m) :=
      ModuleCat.finite_singularHomology_of_contractibleSpace (k := ℚ) ratCoeff _ m
    exact Module.Finite.equiv (ratHMapIso torusBarZeroIso m).symm.toLinearEquiv
  | succ n ih =>
    obtain ⟨hfin, hrank⟩ := ih
    have := hfin
    let e (m : ℕ) := ratHMapIso (torusBarSuccIso n) m
    refine ⟨fun m => Module.Finite.equiv (e m).symm.toLinearEquiv, fun m => ?_⟩
    rw [(e m).toLinearEquiv.finrank_eq]
    change Module.finrank ℚ (ratH (singBar Circle ⊗ singBar (TorusN n)) m) = _
    rw [finrank_ratH_tensor, ← sum_torusPoinc n m]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [finrank_ratH_circleBar, hrank]

/-- **The rational homology of the selected torus bar**: for every `n ≥ 0`,
`dim H_m(B_sing (S¹)ⁿ; ℚ)` is the number of monomials of degree `m/2` in `n` variables for even `m`
and `0` for odd `m`. -/
theorem finrank_ratH_torusBar (n m : ℕ) :
    Module.finrank ℚ (ratH (singBar (TorusN n)) m) =
      if Even m then Nat.multichoose n (m / 2) else 0 :=
  (finite_and_finrank_ratH_torusBar n).2 m

instance finite_ratH_torusBar (n m : ℕ) : Module.Finite ℚ (ratH (singBar (TorusN n)) m) :=
  (finite_and_finrank_ratH_torusBar n).1 m

end StableAdams.ConnectiveComplexKTheory
