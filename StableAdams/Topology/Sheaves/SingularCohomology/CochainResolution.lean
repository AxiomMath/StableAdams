module

public import StableAdams.Topology.Sheaves.Cohomology.FlasqueResolution
public import StableAdams.Topology.Sheaves.SingularCohomology.CochainSheaf
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.SingularCohomology.CochainSheafExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf cohomology of the 0-cocycle sheaf through singular cochains

On a space all of whose opens are paracompact normal and whose
points have arbitrarily small open neighbourhoods with vanishing positive-degree `ConstCoh`, the singular cochain
sheaves `Q^•` form a flasque coresolution of their degree-0 cocycle sheaf
`zSheaf0 = ker(Q⁰ ⟶ Q¹)`; hence its sheaf cohomology `Ext^{n}(ℤ_U, zSheaf0)` is the cohomology of
`Hom(ℤ_U, Q^•)`. Identifying `zSheaf0` with the constant sheaf (degree-0 cocycles are locally constant) and
`Hom(ℤ_U, Q^•)` with singular cochains of `U` are done separately.

* `qCx`: the cochain complex `Q^•` of sheaves;
* `zSheaf0`, `kIncl`;
* **`singExtEquivSucc`**, **`singExtEquivZero`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable (k : Type u) [Field k] {X : TopCat.{u}} (hX : OpensParaNormal X)

/-- **The singular cochain complex of sheaves.** -/
def qCx : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ :=
  CochainComplex.of (fun n => qSheaf k hX n) (fun n => qSheafD k hX n) (fun n => qSheafD_comp k hX n)

lemma qCx_d (n : ℕ) : (qCx k hX).d n (n + 1) = qSheafD k hX n := CochainComplex.of_d _ _ n

/-- **The sheaf of singular 0-cocycles** `ker(Q⁰ ⟶ Q¹)`. -/
def zSheaf0 : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} := kernel (qSheafD k hX 0)

/-- Its inclusion into `Q⁰`. -/
def kIncl : zSheaf0 k hX ⟶ (qCx k hX).X 0 := kernel.ι (qSheafD k hX 0)

lemma mono_kIncl : Mono (kIncl k hX) :=
  ⟨fun g h e => Limits.equalizer.hom_ext e⟩

lemma kIncl_d : kIncl k hX ≫ (qCx k hX).d 0 1 = 0 := by
  rw [qCx_d]; exact kernel.condition _

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

lemma kIncl_exact : (ShortComplex.mk (kIncl k hX) ((qCx k hX).d 0 1) (kIncl_d k hX)).Exact := by
  have h := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk (kernel.ι (qSheafD k hX 0)) (qSheafD k hX 0)
    (kernel.condition _)) (kernelIsKernel _)
  convert h using 2 <;> first | rfl | exact heq_of_eq (qCx_d k hX 0)

include hloc in
lemma qCx_exact (n : ℕ) : (ShortComplex.mk ((qCx k hX).d n (n + 1)) ((qCx k hX).d (n + 1) (n + 2))
    (HomologicalComplex.d_comp_d _ _ _ _)).Exact := by
  have h := qSheaf_exact_succ k hX n (hloc n)
  convert h using 2 <;> first | rfl | exact heq_of_eq (qCx_d k hX n) | exact heq_of_eq (qCx_d k hX (n + 1))

include hloc in
/-- **Sheaf cohomology of the 0-cocycle sheaf by singular cochains**, positive degrees. -/
def singExtEquivSucc (U : Opens X) (n : ℕ) :
    CoResolution.cohH (qCx k hX) (freeOpen U) (n + 1) ≃+ Ext.{u} (freeOpen U) (zSheaf0 k hX) (n + 1) :=
  flasqueCohEquivExtSucc (qCx k hX) (kIncl k hX) (kIncl_d k hX) (mono_kIncl k hX)
    (kIncl_exact k hX) (qCx_exact k hX hloc) (fun p => isFlasque_qSheaf k hX p) U n

include hloc in
/-- **Degree zero.** -/
def singExtEquivZero (U : Opens X) :
    CoResolution.cohH (qCx k hX) (freeOpen U) 0 ≃+ Ext.{u} (freeOpen U) (zSheaf0 k hX) 0 :=
  flasqueCohEquivExtZero (qCx k hX) (kIncl k hX) (kIncl_d k hX) (mono_kIncl k hX)
    (kIncl_exact k hX) (qCx_exact k hX hloc) U

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
