module

public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegree
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The shifted complex and the degree-one cocycle sheaf

For a complex `P^•` of abelian sheaves on a space `Y`, put `Z¹ = ker(P¹ ⟶ P²)`. If `P^•` is exact in
degrees `≥ 2`, then `Z¹ ⟶ P¹ ⟶ P² ⟶ ⋯` is exact, so the shifted complex `P^{•+1}` is a coresolution of `Z¹`.

* `shiftCx`, `shiftCx_d`, `secHShiftEquiv`: the shifted complex `P^{•+1}`;
* `zOne`, `zOneIncl`, `zOneIncl_d`, `mono_zOneIncl`, `zOneIncl_exact`, `shiftCx_exact`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {Y : TopCat.{u}} (P : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ)

/-- **The shifted complex `P^{•+1}`.** -/
def shiftCx : CochainComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun n => P.X (n + 1)) (fun n => P.d (n + 1) (n + 2)) (fun _ => P.d_comp_d _ _ _)

lemma shiftCx_d (n : ℕ) : (shiftCx P).d n (n + 1) = P.d (n + 1) (n + 2) := by simp [shiftCx]

/-- Section cohomology of the shifted complex is that of `P` one degree up. -/
def secHShiftEquiv (V : Opens Y) (m : ℕ) : secH (shiftCx P) V (m + 1) ≃+ secH P V (m + 2) :=
  ((secHEquivConcH (shiftCx P) V (m + 1)).trans
    (concHCongr (A := fun n => (P.X (n + 1)).obj.obj (op V))
      (d := fun n => (((shiftCx P).d n (n + 1)).hom.app (op V)).hom)
      (d' := fun n => ((P.d (n + 1) (n + 2)).hom.app (op V)).hom)
      (funext fun n => by rw [shiftCx_d]; rfl) (m + 1))).trans (secHEquivConcH P V (m + 2)).symm

/-- **The degree-one cocycle sheaf** `ker(P¹ ⟶ P²)`. -/
def zOne : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u} := kernel (P.d 1 2)

/-- Its inclusion into `P¹`. -/
def zOneIncl : zOne P ⟶ (shiftCx P).X 0 := kernel.ι (P.d 1 2)

lemma mono_zOneIncl : Mono (zOneIncl P) := ⟨fun _ _ e => Limits.equalizer.hom_ext e⟩

lemma zOneIncl_d : zOneIncl P ≫ (shiftCx P).d 0 1 = 0 := by
  rw [shiftCx_d]; exact kernel.condition _

lemma zOneIncl_exact : (ShortComplex.mk (zOneIncl P) ((shiftCx P).d 0 1) (zOneIncl_d P)).Exact := by
  have h := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι (P.d 1 2)) (P.d 1 2)
    (kernel.condition _)) (kernelIsKernel _)
  convert h using 2 <;> rfl

lemma shiftCx_exact (hP : ∀ n, (ShortComplex.mk (P.d (n + 1) (n + 2)) (P.d (n + 2) (n + 3))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact) (n : ℕ) :
    (ShortComplex.mk ((shiftCx P).d n (n + 1)) ((shiftCx P).d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact := by
  have h := hP n
  convert h using 2 <;> first | rfl | exact heq_of_eq (shiftCx_d P n) | exact heq_of_eq (shiftCx_d P (n + 1))

variable {X : TopCat.{u}} (f : X ⟶ Y) (k : Type u) [Field k] (hX : OpensParaNormal X)
  (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
