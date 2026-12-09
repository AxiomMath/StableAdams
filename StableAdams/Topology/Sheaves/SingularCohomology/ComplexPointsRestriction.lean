module

public import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPoints
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the constant-sheaf/singular comparison on the analytic point space

For opens `V ≤ U` of the actual point space `AffPt A` of a
finite-type `ℂ`-algebra, `affPtConstExtEquivSucc` carries restriction of constant-sheaf cohomology classes
(precomposition with `ℤ_V ⟶ ℤ_U`) to singular restriction along `Sing V ⟶ Sing U`.

* `extIsoEquiv_pre`;
* **`affPtConstExtEquivSucc_natural`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- Transport along an isomorphism in the second variable commutes with precomposition. -/
lemma extIsoEquiv_pre {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] {A A' F G : C} (g : A' ⟶ A)
    (e : F ≅ G) (n : ℕ) (x : Ext.{0} A F n) :
    extIsoEquiv A' e n ((Ext.mk₀ g).comp x (zero_add n)) = (Ext.mk₀ g).comp (extIsoEquiv A e n x) (zero_add n) := by
  change ((Ext.mk₀ g).comp x (zero_add n)).comp (Ext.mk₀ e.hom) (add_zero n) =
    (Ext.mk₀ g).comp (x.comp (Ext.mk₀ e.hom) (add_zero n)) (zero_add n)
  rw [Ext.comp_assoc (Ext.mk₀ g) x (Ext.mk₀ e.hom) (zero_add n) (add_zero n) (by omega)]

variable {A : Type} [CommRing A] [Algebra ℂ A] (k : Type) [Field k]

/-- **Restriction compatibility of constant-sheaf cohomology with singular cohomology on `AffPt A`.** -/
theorem affPtConstExtEquivSucc_natural [Algebra.FiniteType ℂ A] {V U : Opens (TopCat.of (AffPt A))} (h : V ⟶ U)
    (n : ℕ) (x : Ext.{0} (freeOpen U) ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A)))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of k)) (n + 1)) :
    affPtConstExtEquivSucc k V n ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp h)) (n + 1) (affPtConstExtEquivSucc k U n x) := by
  change affPtExtConstCohSucc k V n (extIsoEquiv _ _ (n + 1) ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _))) =
    ConstCoh.Hmap k _ (n + 1) (affPtExtConstCohSucc k U n (extIsoEquiv _ _ (n + 1) x))
  rw [extIsoEquiv_pre]
  exact singExtConstCohSucc_natural k paraNormal_affPt _ h n _

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
