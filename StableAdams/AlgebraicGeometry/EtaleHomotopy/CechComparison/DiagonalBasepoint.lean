module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Canonical basepoints of the diagonal types

Let `x₀ : Spec Ω ⟶ X_0` be a geometric point of the degree-`0` scheme. For a pointed rigid
hypercovering `S` of `X_•`, the degree-`0` rigid cover `A₀` of `X_0` carries a chosen geometric
lift `u_{x₀}` of `x₀` in its `x₀`-component, and rigid maps preserve the chosen lifts.

* `ptP S`: the vertex of `diag(PB S)` given by `π₀` of `u_{x₀}`, transported to `U_{0,0}` by `e₀`;
* `ptQ S`: the vertex of `diag(QB S)` given by `π₀` of the corresponding point of the degree-`0`
  Čech term;
* `ptP_map`, `ptQ_map`: compatibility with refinements;
* `αB_ptP`: the comparison sends `ptP S` to `ptQ S`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FatSimplicial


variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)] (x₀ : Spec (.of Ω) ⟶ X.obj (op ⦋0⦌))

/-- The geometric point of `U_{0,0}`. -/
def gP (S : SimplicialRigidHypercover Ω X) : Spec (.of Ω) ⟶ ((S.hc ⦋0⦌).W.obj (op ⦋0⦌)).left :=
  ((S.hc ⦋0⦌).A₀.nbhd x₀).u ≫ Sigma.ι (fun y => ((S.hc ⦋0⦌).A₀.nbhd y).U) x₀ ≫
    (S.hc ⦋0⦌).e₀.inv

lemma u_ι_congr (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (X.obj (op ⦋0⦌))) {y : Spec (.of Ω) ⟶ X.obj (op ⦋0⦌)}
    (h : y = x₀) :
    (A.nbhd y).u ≫ Sigma.ι (fun z => (A.nbhd z).U) y =
      (A.nbhd x₀).u ≫ Sigma.ι (fun z => (A.nbhd z).U) x₀ := by
  subst h; rfl

lemma gP_comp {S S' : SimplicialRigidHypercover Ω X} (f : S' ⟶ S) :
    gP x₀ S' ≫ ((f.c ⦋0⦌).f.app (op ⦋0⦌)).left = gP x₀ S := by
  have hw := (f.c ⦋0⦌).hw₀
  have e : (S'.hc ⦋0⦌).e₀.inv ≫ ((f.c ⦋0⦌).f.app (op ⦋0⦌)).left =
      (f.c ⦋0⦌).h₀.total ≫ (S.hc ⦋0⦌).e₀.inv := by
    rw [← hw]
    simp
  simp only [gP, Category.assoc]
  rw [e, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total_assoc, ← Category.assoc ((S'.hc ⦋0⦌).A₀.nbhd x₀).u,
    (f.c ⦋0⦌).h₀.pt, ← Category.assoc, u_ι_congr x₀ _ (Category.comp_id x₀), Category.assoc]

/-! ### The pointed diagonal types -/


end FatSimplicial

end StableAdams.EtaleHomotopyType
