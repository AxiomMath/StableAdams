module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercover
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ColumnsBounded
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.FiniteType
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicityOfEffacement
import StableAdams.AlgebraicGeometry.Analytification.PathComponentsFiniteType
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SimplicialBounded
import StableAdams.AlgebraicGeometry.Analytification.ResidueFieldEmbedding
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.Affine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison theorem degree by degree from killing in bounded degrees

`RDom.HigherKilling` (Algebra) asks for killing in every degree `q + 2`. The comparison theorem in
degree `n` uses it only in degrees `≤ n`.

* `HigherKillingLe p N`: every class of `H^{q+2}(Z^{an}; 𝔽_p)` with `q + 2 ≤ N`, `Z` affine of finite
  type over `ℂ`, dies on an étale surjection. `higherKillingLe_of_higherKilling`: implied by
  `HigherKilling`.
* `analyticLocalAcyclicLe_of_killingLe`: local acyclicity in degrees `≤ N` (degree `1` from the
  unconditional `RDom.h1_killing`).
* **`artinComparisonHyp_le_of_killingLe`**: `ArtinComparisonHyp (ZMod p) X n` for `n ≤ N`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace Pi0

open StableAdams.AlgebraicPermutativeCategories AnalyticMiddle Artin Generality LiftOver ConstCoh

/-- **Killing in degrees `q + 2 ≤ N`** (the bounded part of `RDom.HigherKilling`). -/
def HigherKillingLe (p : ℕ) [Fact p.Prime] (N : ℕ) : Prop :=
  ∀ (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] (q : ℕ), q + 2 ≤ N →
    ∀ c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) (q + 2),
    ∃ (W : Over SpecC) (g : W ⟶ Z), Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) (q + 2) c = 0

variable (p : ℕ) [Fact p.Prime]

theorem higherKillingLe_of_higherKilling (hHK : RDom.HigherKilling) (N : ℕ) :
    HigherKillingLe p N :=
  fun Z _ _ q _ c => hHK p Z q c

variable {p}

/-- **Local acyclicity in degrees `≤ N`** from killing in degrees `2, …, N`. -/
theorem analyticLocalAcyclicLe_of_killingLe {N : ℕ} (h : HigherKillingLe p N) (Z : Over SpecC)
    [LocallyOfFiniteType Z.hom] : AnalyticLocalAcyclicLe (ZMod p) N Z :=
  analyticLocalAcyclicLe_of_affine (ZMod p) (fun Z hA hL q hq c => by
    have := hA
    have := hL
    cases q with
    | zero =>
      obtain ⟨W, g, -, he, hs, hc⟩ := RDom.h1_killing p Z c
      exact ⟨W, g, he, hs, hc⟩
    | succ q' => exact h Z q' (by omega) c) Z

variable (X : SimplicialObject (Over SpecC)) (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)

include hL in
/-- **The comparison theorem in degrees `≤ N`** from killing in degrees `2, …, N`. -/
theorem artinComparisonHyp_le_of_killingLe {N : ℕ} (h : HigherKillingLe p N) (n : ℕ) (hn : n ≤ N) :
    letI := isLocallyNoetherian_of_lft X hL
    ArtinComparisonHyp (ZMod p) X n := by
  let := isLocallyNoetherian_of_lft X hL
  exact artinComparisonHyp_le (ZMod p) X hL
    (fun m => by have := hL m; exact hres_of_lft (X.obj (op ⦋m⦌))) N
    (fun Z hZ => by have := hZ; exact analyticLocalAcyclicLe_of_killingLe h Z)
    (fun Z hZ => by have := hZ; exact analyticPi0Coh_lft (ZMod p) Z) n hn

end Pi0

end StableAdams.EtaleHomotopyType
