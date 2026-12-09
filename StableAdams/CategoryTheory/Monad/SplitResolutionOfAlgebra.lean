module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.SplitCoaugmented
public import StableAdams.AlgebraicTopology.Completion.Rational.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebras over the resolution monad are complete

Generic Bousfield–Kan completeness input. Let `T` be a monad on a category `C` and
`M = (A, a : T A ⟶ A)` an Eilenberg–Moore algebra. In the cosimplicial resolution
`resolution T A` (`C^n = T^{n+1} A`, outermost `T` = position `0`, `d^0 = η T^{n+1}`,
`d^{i+1} = T d^i`, `s^0 = μ T^n`, `s^{i+1} = T s^i`), the maps
`q_n = T^{n+1} a : T^{n+2} A ⟶ T^{n+1} A` and `q₀ = a : T A ⟶ A` — the algebra structure applied
at the *innermost* end — form an extra codegeneracy on the *last* side. For `C = SSet` this is a
`SplitAugmentedTot.RightSplitting` of the coaugmentation `A ⟶ C_T^• A`, so the augmentation
`A ⟶ Tot (C_T^• A)` (which is literally the library's completion unit) has a retraction, a
homotopy, and is a Kan–Quillen weak equivalence, with no fibrancy hypothesis.

Application: the underlying simplicial set of every simplicial `R`-module is an algebra over the
affine monad `A_R` through `v ↦ Σ vₓ x` (`moduleAlgebra`), so its unit is a weak equivalence
(`module_unit_isWeakEquivalence`). The completion units `completionUnit p`, `completionUnit₀ p`
and `ratCompletionUnit` are augmentations of this kind, and `ratCompletionUnit` is a weak
equivalence on the underlying simplicial set of a simplicial `ℚ`-module
(`ratCompletionUnit_module_isWeakEquivalence`).
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open StableAdams.ArithmeticFractureSquare.MonadResolution

/-! ### The extra codegeneracy of an algebra, in any category -/

section General

variable {C : Type*} [Category C] {T : Monad C} (M : Monad.Algebra T)

/-- `inner M n = T^n a : T^{n+1} A ⟶ T^n A`. -/
def inner (n : ℕ) : pw T (n + 1) M.A ⟶ pw T n M.A :=
  match n with
  | 0 => M.a
  | n + 1 => T.map (inner n)

lemma inner_zero : inner M 0 = M.a := rfl

lemma inner_succ (n : ℕ) : inner M (n + 1) = T.map (inner M n) := rfl

/-- `q_{n+1} d^{n+1} = 1`. -/
theorem δ_last_inner (n : ℕ) :
    (resolution T M.A).δ (Fin.last (n + 1)) ≫ inner M (n + 1) = 𝟙 _ := by
  induction n with
  | zero =>
    change (resolution T M.A).δ (1 : Fin 2) ≫ T.map M.a = 𝟙 _
    rw [resolution_δ_one_zero]
    exact (T.map_comp _ _).symm.trans ((congrArg T.map M.unit).trans (T.map_id _))
  | succ n ih =>
    rw [← Fin.succ_last, resolution_δ_succ]
    exact (T.map_comp _ _).symm.trans ((congrArg T.map ih).trans (T.map_id _))

/-- `q_1 d^0 = u q_0`. -/
theorem δ_zero_inner_one :
    (resolution T M.A).δ (0 : Fin 2) ≫ inner M 1 = M.a ≫ coaug T M.A ⦋0⦌ := by
  have hc : coaug T M.A ⦋0⦌ = T.η.app M.A := augmentedResolution_hom_app_zero T M.A
  rw [resolution_δ_zero, hc]
  exact (T.η.naturality M.a).symm

/-- `q_{n+2} d^i = d^i q_{n+1}` for `0 ≤ i ≤ n + 1`. -/
theorem δ_castSucc_inner : ∀ (n : ℕ) (i : Fin (n + 2)),
    (resolution T M.A).δ i.castSucc ≫ inner M (n + 2) =
      inner M (n + 1) ≫ (resolution T M.A).δ i := by
  intro n
  induction n with
  | zero =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_δ_zero, resolution_δ_zero]
      exact (T.η.naturality _).symm
    | succ j =>
      obtain rfl : j = 0 := Subsingleton.elim _ _
      have hc : coaug T M.A ⦋0⦌ = T.η.app M.A := augmentedResolution_hom_app_zero T M.A
      change (resolution T M.A).δ (0 : Fin 2).succ ≫ T.map (inner M 1) =
        T.map M.a ≫ (resolution T M.A).δ (1 : Fin 2)
      rw [resolution_δ_succ, resolution_δ_one_zero]
      exact (T.map_comp _ _).symm.trans
        ((congrArg T.map ((δ_zero_inner_one M).trans (congrArg (M.a ≫ ·) hc))).trans (T.map_comp _ _))
  | succ m ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_δ_zero, resolution_δ_zero]
      exact (T.η.naturality _).symm
    | succ j =>
      rw [← Fin.succ_castSucc, resolution_δ_succ, resolution_δ_succ]
      exact (T.map_comp _ _).symm.trans ((congrArg T.map (ih j)).trans (T.map_comp _ _))

/-- `q_{n+1} s^i = s^i q_{n+2}` for `0 ≤ i < n + 1`. -/
theorem σ_castSucc_inner : ∀ (n : ℕ) (i : Fin (n + 1)),
    (resolution T M.A).σ i.castSucc ≫ inner M (n + 1) =
      inner M (n + 2) ≫ (resolution T M.A).σ i := by
  intro n
  induction n with
  | zero =>
    intro i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Fin.castSucc_zero, resolution_σ_zero, resolution_σ_zero]
    exact (T.μ.naturality _).symm
  | succ m ih =>
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, resolution_σ_zero, resolution_σ_zero]
      exact (T.μ.naturality _).symm
    | succ j =>
      rw [← Fin.succ_castSucc, resolution_σ_succ, resolution_σ_succ]
      exact (T.map_comp _ _).symm.trans ((congrArg T.map (ih j)).trans (T.map_comp _ _))

/-- `q_n s^n = q_n q_{n+1}` (with `q_{-1} = q₀`, i.e. `n = 0` is `a μ = a (T a)`). -/
theorem σ_last_inner (n : ℕ) :
    (resolution T M.A).σ (Fin.last n) ≫ inner M n = inner M (n + 1) ≫ inner M n := by
  induction n with
  | zero =>
    change (resolution T M.A).σ (0 : Fin 1) ≫ M.a = T.map M.a ≫ M.a
    rw [resolution_σ_zero]
    exact M.assoc
  | succ n ih =>
    rw [← Fin.succ_last, resolution_σ_succ]
    exact (T.map_comp _ _).symm.trans ((congrArg T.map ih).trans (T.map_comp _ _))

/-- `q₀ u = 1`. -/
theorem coaug_zero_a : coaug T M.A ⦋0⦌ ≫ M.a = 𝟙 M.A := by
  rw [show coaug T M.A ⦋0⦌ = T.η.app M.A from augmentedResolution_hom_app_zero T M.A]
  exact M.unit

end General

/-! ### Simplicial sets: the right splitting and the weak equivalence -/

section SSet

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory

variable {T : Monad SSet.{u}} (M : Monad.Algebra T)

/-- **The algebra structure is a right splitting** of the coaugmented resolution
`A ⟶ C_T^• A`: `q₀ = a`, `q_n = T^{n+1} a`. -/
def rightSplitting : SplitAugmentedTot.RightSplitting (augmentedResolution T M.A).hom where
  q₀ := M.a
  q n := inner M (n + 1)
  coaug_q₀ := coaug_zero_a M
  δ_last_q := δ_last_inner M
  δ_zero_q_zero := δ_zero_inner_one M
  δ_castSucc_q := δ_castSucc_inner M
  σ_castSucc_q := σ_castSucc_inner M
  σ_zero_q₀ := σ_last_inner M 0
  σ_last_q n := σ_last_inner M (n + 1)

/-- The augmentation `SplitAugmentedTot.augmentation` is the map `totLift` of the coaugmentation
(i.e. the completion unit when `T` is a completion monad). -/
theorem augmentation_eq_totLift :
    SplitAugmentedTot.augmentation (augmentedResolution T M.A).hom =
      totLift (augmentedResolution T M.A).hom := rfl

/-- **Completeness of algebras.** For every algebra `M = (A, a)` over a monad `T` on `SSet`, the
unit `A ⟶ Tot (C_T^• A)` has the retraction `p` (`unit ≫ p = 𝟙`), a simplicial homotopy
`𝟙 ≃ p ≫ unit` fixing the image of the unit, and is a Kan–Quillen weak equivalence. -/
theorem algebra_unit_complete :
    totLift (augmentedResolution T M.A).hom ≫ (rightSplitting M).retraction = 𝟙 M.A ∧
      (totLift (augmentedResolution T M.A).hom ▷ Δ[1]) ≫ (rightSplitting M).homotopy.h =
        fst _ _ ≫ totLift (augmentedResolution T M.A).hom ∧
      SSetW.IsWeakEquivalence (totLift (augmentedResolution T M.A).hom) :=
  (SplitAugmentedTot.split_augmented_cosimplicial_totalization
    (augmentedResolution T M.A)).2 (rightSplitting M)

theorem algebra_unit_isWeakEquivalence :
    SSetW.IsWeakEquivalence (totLift (augmentedResolution T M.A).hom) :=
  (algebra_unit_complete M).2.2

end SSet

/-! ### Simplicial modules are algebras over the affine monad -/

section Modules

open StableAdams.ArithmeticFractureSquare.Affine Finsupp

variable {R : Type u} [CommRing R]

/-- Evaluation of a formal combination in a module: `v ↦ Σ vₓ x`. -/
def evalSum {V : Type u} [AddCommGroup V] [Module R V] (v : V →₀ R) : V := v.sum fun x c => c • x

lemma evalSum_add {V : Type u} [AddCommGroup V] [Module R V] (v w : V →₀ R) :
    evalSum (v + w) = evalSum v + evalSum w :=
  sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

lemma evalSum_single {V : Type u} [AddCommGroup V] [Module R V] (x : V) (c : R) :
    evalSum (single x c) = c • x :=
  sum_single_index (zero_smul _ _)

lemma evalSum_zero {V : Type u} [AddCommGroup V] [Module R V] :
    evalSum (0 : V →₀ R) = 0 := sum_zero_index

lemma evalSum_mapDomain {V W : Type u} [AddCommGroup V] [Module R V] [AddCommGroup W]
    [Module R W] (f : V →ₗ[R] W) (v : V →₀ R) :
    evalSum (mapDomain f v) = f (evalSum v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [evalSum_zero]
  | add v w hv hw => rw [mapDomain_add, evalSum_add, evalSum_add, hv, hw, map_add]
  | single x c => rw [mapDomain_single, evalSum_single, evalSum_single, map_smul]

lemma evalSum_smul {V : Type u} [AddCommGroup V] [Module R V] (c : R) (v : V →₀ R) :
    evalSum (c • v) = c • evalSum v := by
  induction v using Finsupp.induction_linear with
  | zero => simp [evalSum_zero]
  | add v w hv hw => rw [smul_add, evalSum_add, evalSum_add, hv, hw, smul_add]
  | single x d => rw [smul_single, evalSum_single, evalSum_single, smul_smul, smul_eq_mul]

lemma evalSum_flat {V : Type u} [AddCommGroup V] [Module R V] (w : A R V →₀ R) :
    evalSum (flat w) = evalSum (mapDomain (fun a : A R V => evalSum a.1) w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [flat, evalSum_zero]
  | add v w hv hw => rw [flat_add, evalSum_add, hv, hw, mapDomain_add, evalSum_add]
  | single a c => rw [flat_single, evalSum_smul, mapDomain_single, evalSum_single]

variable (G : SimplicialObject (ModuleCat.{u} R))

/-- The underlying simplicial set of a simplicial `R`-module. -/
abbrev U : SSet.{u} := G ⋙ forget (ModuleCat.{u} R)

/-- The structure map `A_R (U G) ⟶ U G`, `v ↦ Σ vₓ x`, degreewise. -/
def moduleStructureMap : (simplicialMonad R).obj (U G) ⟶ U G where
  app n := TypeCat.ofHom fun v : A R (G.obj n) => evalSum v.1
  naturality m n f := by
    ext v
    exact (evalSum_mapDomain (G.map f).hom v.1)

/-- **A simplicial `R`-module is an algebra over the affine monad `A_R`.** -/
def moduleAlgebra : Monad.Algebra (simplicialMonad R) where
  A := U G
  a := moduleStructureMap G
  unit := by
    ext n x
    change @evalSum R _ (G.obj n) _ _ (single x (1 : R)) = x
    rw [evalSum_single, one_smul]
  assoc := by
    ext n w
    change evalSum (flat w.1) = evalSum (mapDomain (fun a : A R (G.obj n) => evalSum a.1) w.1)
    exact evalSum_flat w.1

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory

/-- **Simplicial modules are `A_R`-complete**: for every simplicial `R`-module `G` the unit
`U G ⟶ Tot (C^•_{A_R} (U G))` is a weak equivalence (with retraction and homotopy). -/
theorem module_unit_isWeakEquivalence :
    SSetW.IsWeakEquivalence (totLift (augmentedResolution (simplicialMonad R) (U G)).hom) :=
  algebra_unit_isWeakEquivalence (moduleAlgebra G)

end Modules

/-! ### The concrete completions -/

section Concrete

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Affine StableAdams.GammaSpaceHomotopyTheory

/-- The `𝔽_p`-completion unit is the augmentation of the coaugmented resolution. -/
theorem completionUnit_eq_augmentation (p : ℕ) [Fact p.Prime] (X : SSet.{u}) :
    completionUnit p X = SplitAugmentedTot.augmentation (augmentedResolution (Ap.{u} p) X).hom :=
  rfl

theorem completionUnit₀_eq_augmentation (p : ℕ) [Fact p.Prime] (X : SSet.{0}) :
    completionUnit₀ p X =
      SplitAugmentedTot.augmentation (augmentedResolution (simplicialMonad (ZMod p)) X).hom :=
  rfl

/-- The `ℚ`-completion unit is the augmentation of the coaugmented resolution. -/
theorem ratCompletionUnit_eq_augmentation (X : SSet.{u}) :
    ratCompletionUnit X = SplitAugmentedTot.augmentation (augmentedResolution AQ.{u} X).hom :=
  rfl

/-- `ℚ`-completion unit on a simplicial `ULift ℚ`-module. -/
theorem ratCompletionUnit_module_isWeakEquivalence
    (G : SimplicialObject (ModuleCat.{u} Qu.{u})) :
    SSetW.IsWeakEquivalence (ratCompletionUnit (U G)) :=
  module_unit_isWeakEquivalence G

end Concrete

end StableAdams.ArithmeticFractureSquare.BKCompleteness
