module

public import StableAdams.Topology.Sheaves.Leray.FlasquePushforward
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sections of a pushed complex commute with restriction

For a continuous `f : X ⟶ Y` and a complex `R^•` of abelian sheaves on `X`, the identification
`secHPushEquiv` of the cohomology of `(f_* R^•)(V)` with that of `R^•(f⁻¹ V)` commutes, in positive degrees,
with restriction along `V ⟶ W` (`secHPushEquiv_natural`).

* `pushCx_d_funext`, `secHPushEquiv_apply`, `secHPushEquiv_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

lemma pushCx_d_funext (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
    (V : Opens Y) :
    (fun m => (((pushCx f R).d m (m + 1)).hom.app (op V)).hom) =
      (fun m => ((R.d m (m + 1)).hom.app (op ((Opens.map f).obj V))).hom) :=
  funext fun m => by rw [pushCx_d]; rfl

lemma secHPushEquiv_apply (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
    (V : Opens Y) (n : ℕ) (x : secH (pushCx f R) V (n + 1)) :
    secHPushEquiv f R V (n + 1) x = concHCongr (pushCx_d_funext f R V) (n + 1) x := rfl

/-- **Sections of the pushed complex commute with restriction.** -/
theorem secHPushEquiv_natural (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
    {V W : Opens Y} (h : V ⟶ W) (n : ℕ) (c : secH (pushCx f R) W (n + 1)) :
    secHPushEquiv f R V (n + 1) (secHRes (pushCx f R) h n c) =
      secHRes R ((Opens.map f).map h) n (secHPushEquiv f R W (n + 1) c) := by
  rw [secHPushEquiv_apply, secHPushEquiv_apply]
  have e1 := secHRes_eq (pushCx f R) h n c
  have e2 := secHRes_eq R ((Opens.map f).map h) n (concHCongr (pushCx_d_funext f R W) (n + 1) c)
  have e3 := concHCongr_natural (pushCx_d_funext f R W) (pushCx_d_funext f R V)
    (fun m => (((pushCx f R).X m).obj.map h.op).hom) (secRes_d (pushCx f R) h) (secRes_d R ((Opens.map f).map h)) n c
  exact (congrArg (concHCongr (pushCx_d_funext f R V) (n + 1)) e1).trans (e3.trans e2.symm)

variable (k : Type u) [Field k] (hX : OpensParaNormal X)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
