module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.SimplyConnected
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.ReducedHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.UnreducedComparison
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.NegativeStableHomotopy
import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Comparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connectivity of the realized levels of a reduced Γ-space, and negative stable groups

For a reduced Γ-space `B` (universe `0`) and every level `n`:

* **`isZero_singHomology_nablaLevel`**: `H_j(Sing |∇B(n)|; ℤ) = 0` for `1 ≤ j < n` (reduced homology vanishing
  `isZero_redHomology_nablaLevel`, the reduced/unreduced comparison and the unit quasi-isomorphism
  `K → Sing |K|`);
* **`subsingleton_pi_nablaLevel`**: `π_j(|∇B(n)|, ∗) = 0` for every `j < n` — `π₀` and `π₁` by
  `subsingleton_pi0_nablaLevel`, `subsingleton_pi1_nablaLevel`, and `π_{k+2}` by the Tau Ceti Hurewicz
  isomorphism by strong induction on `j`;
* **`isZero_stableHomotopyGroup_nabla`**: `π_q(∇B) = 0` for every `q < 0`. The special-Γ-space form
  `isZero_stableHomotopyGroup_nabla_of_isSpecial` follows (specialness is not used).
-/

noncomputable section

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

/-- **`H_j(Sing |∇B(n)|; ℤ) = 0` for `1 ≤ j < n`.** -/
theorem isZero_singHomology_nablaLevel (B : GammaSpace.{0}) (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j < n) :
    IsZero ((TopCat.toSSet.obj (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n)))).homology
      (ModuleCat.of ℤ ℤ) j) := by
  have h := isZero_homology_of_redHomology (ModuleCat.of ℤ ℤ) (B.nablaLevel n) j hj1
    (isZero_redHomology_nablaLevel (ModuleCat.of ℤ ℤ) n B j hjn)
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit ℤ (PtSSet.toSSet.obj (B.nablaLevel n)) j
  exact h.of_iso (asIso (SSet.homologyMap (sSetTopAdj.unit.app (PtSSet.toSSet.obj (B.nablaLevel n))) (ModuleCat.of ℤ ℤ) j)).symm

/-- **`π_j(|∇B(n)|, ∗) = 0` for every `j < n`.** -/
theorem subsingleton_pi_nablaLevel (B : GammaSpace.{0}) (n : ℕ) :
    ∀ j < n, Subsingleton (HomotopyGroup (Fin j) (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n)))
      (PtSSet.realBase (B.nablaLevel n))) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  match j, ih, hj with
  | 0, _, hj =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact subsingleton_pi0_nablaLevel B m _
  | 1, _, hj =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact subsingleton_pi1_nablaLevel B m
  | k + 2, ih, hj =>
    have e := HomotopyGroup.cubicalHurewiczSingularHomologyAddEquiv (n := k)
      (X := SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n))) (x := PtSSet.realBase (B.nablaLevel n))
      (fun i hi => ih i hi (by omega))
    have hz := isZero_singHomology_nablaLevel B n (k + 2) (by omega) hj
    have : Subsingleton (((TauCeti.singularChains ℤ).obj
        (TopCat.of (SSet.toTop.obj (PtSSet.toSSet.obj (B.nablaLevel n))))).homology (k + 2)) :=
      ModuleCat.subsingleton_of_isZero hz
    exact e.injective.subsingleton

/-- **The negative stable homotopy groups of `∇B` vanish** for every reduced Γ-space `B`. -/
theorem isZero_stableHomotopyGroup_nabla (B : GammaSpace.{0}) (q : ℤ) (hq : q < 0) :
    IsZero (B.nabla.stableHomotopyGroup q) :=
  isZero_stableHomotopyGroup_of_levelConnected B.nabla
    (fun N j hj => subsingleton_pi_nablaLevel B N j hj) q hq

/-- **Special Γ-spaces have connective spectra**: `π_q(∇B) = 0` for `q < 0`. -/
theorem isZero_stableHomotopyGroup_nabla_of_isSpecial :
    (B : GammaSpace.{0}) → B.IsSpecial → (q : ℤ) → q < 0 → IsZero (B.nabla.stableHomotopyGroup q) :=
  fun B _ q hq => isZero_stableHomotopyGroup_nabla B q hq

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
