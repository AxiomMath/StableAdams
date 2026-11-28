module

public import StableAdams.Topology.Sheaves.Cohomology.FlasqueAcyclic
public import StableAdams.Topology.Sheaves.Cohomology.AcyclicCoresolution
import Mathlib.Tactic.Linter.HaveILetI

@[expose] public section

/-!
# Flasque resolutions compute sheaf cohomology

For an abelian sheaf `F` on a topological space `X` and a
coresolution `0 ⟶ F ⟶ R⁰ ⟶ R¹ ⟶ ⋯` by flasque sheaves, `Ext^n(ℤ_U, F)` (Mathlib's `Ext.{u}` in sheaves on
opens, i.e. `Hⁿ(U, F)`) is the cohomology of `Hom(ℤ_U, R^•)`, which `secEquiv` identifies with the
sections `R^•(U)`.

* **`flasqueCohEquivExtSucc`**, **`flasqueCohEquivExtZero`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X : TopCat.{u}}

variable (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
  {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (η : F ⟶ R.X 0) (wη : η ≫ R.d 0 1 = 0)
  (hη : Mono η) (hex₀ : (ShortComplex.mk η (R.d 0 1) wη).Exact)
  (hex : ∀ n, (ShortComplex.mk (R.d n (n + 1)) (R.d (n + 1) (n + 2))
      (HomologicalComplex.d_comp_d _ _ _ _)).Exact)
  (hfl : ∀ p, TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (R.X p))

include hfl in
/-- **Flasque coresolutions compute positive-degree sheaf cohomology.** -/
def flasqueCohEquivExtSucc (U : Opens X) (n : ℕ) :
    CoResolution.cohH R (freeOpen U) (n + 1) ≃+ Ext.{u} (freeOpen U) F (n + 1) :=
  CoResolution.cohEquivExtSucc (freeOpen U) hη hex₀ hex
    (fun p q x => by haveI := hfl p; exact ext_succ_eq_zero_of_isFlasque U q (R.X p) x) n

/-- **Degree zero.** -/
def flasqueCohEquivExtZero (U : Opens X) :
    CoResolution.cohH R (freeOpen U) 0 ≃+ Ext.{u} (freeOpen U) F 0 :=
  CoResolution.cohEquivExtZero (freeOpen U) hη hex₀ hex

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
