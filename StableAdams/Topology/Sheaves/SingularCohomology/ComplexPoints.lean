module

public import StableAdams.Topology.Sheaves.SingularCohomology.ZeroCocycleSheaf
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegree
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsPathConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf cohomology of the constant sheaf on the analytic point space is singular cohomology

For a finite-type `ℂ`-algebra `A`, a field `k`, an open `U` of the
actual point space `AffPt A` and `n : ℕ`, the sheaf cohomology `Ext^{n+1}(ℤ_U, k_X)` of Mathlib's constant abelian
sheaf `k_X = constantSheaf (AddCommGrpCat.of k)` on the site of opens is `ConstCoh.H k (Sing U) (n + 1)`.
The topological inputs are proved: metrizability, small acyclic neighbourhoods and small
neighbourhoods joined to their centre (`exists_joined_open_nbhd`).

* `extIsoEquiv`: `Ext` in the second variable along an isomorphism;
* `hpath_affPt`;
* **`constantSheafIsoZ0_affPt`**, **`affPtConstExtEquivSucc`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- `Ext(A, -)` along an isomorphism in the second variable. -/
def extIsoEquiv {C : Type*} [Category C] [Abelian C] [HasExt.{0} C] (A : C) {F G : C} (e : F ≅ G) (n : ℕ) :
    Ext.{0} A F n ≃+ Ext.{0} A G n :=
  ((extFunctorObj A n).mapIso e).addCommGroupIsoToAddEquiv

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- Small open neighbourhoods joined to their centre, in the `Opens` form. -/
theorem hpath_affPt [Algebra.FiniteType ℂ A] (x : TopCat.of (AffPt A)) (O : Opens (TopCat.of (AffPt A)))
    (hx : x ∈ O) : ∃ N : Opens (TopCat.of (AffPt A)), x ∈ N ∧ N ≤ O ∧ ∀ y ∈ N, JoinedIn (N : Set (AffPt A)) x y := by
  obtain ⟨N, hN, hxN, hNO, hj⟩ := HigherKilling.exists_joined_open_nbhd (A := A) x O O.isOpen hx
  exact ⟨⟨N, hN⟩, hxN, hNO, hj⟩

variable (k : Type) [Field k]

/-- **On the actual point space the singular 0-cocycle sheaf is the constant sheaf.** -/
def constantSheafIsoZ0_affPt [Algebra.FiniteType ℂ A] :
    (constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of k) ≅ zSheaf0 k (paraNormal_affPt (A := A)) :=
  constantSheafIsoZ0 k paraNormal_affPt (fun x O hx => hpath_affPt x O hx)

/-- **Sheaf cohomology of the constant sheaf `k` on an open of the actual point space is singular cohomology**, in
positive degrees. -/
def affPtConstExtEquivSucc [Algebra.FiniteType ℂ A] (U : Opens (TopCat.of (AffPt A))) (n : ℕ) :
    Ext.{0} (freeOpen U) ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of k)) (n + 1) ≃+ ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (n + 1) :=
  (extIsoEquiv (freeOpen U) (constantSheafIsoZ0_affPt (A := A) k) (n + 1)).trans (affPtExtConstCohSucc k U n)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
