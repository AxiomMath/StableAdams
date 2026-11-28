module

public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.KillingMap
public import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.PrincipalModelHomotopy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ContractibleTotalSpace
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.Step
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.UnitHomotopyFirstDegree
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational killing tower and the rational completion unit

`KH B b₀ c`: `B` has one component, `π_{j+1}(B, y) = 1` for `j ≤ c` at every vertex, and every
`π_{k+2}(B, b₀)` is uniquely divisible.

* **`tower_bijective`**: under `KH B b₀ c`, the unit `B ⟶ ℚ_∞ B` is bijective on every `π_m` at
  `b₀`. Proof by induction on `m - c`: low degrees are trivial on both sides, degree `c + 2` is the
  rational Hurewicz input (`bijective_mapπ_ratCompletionUnit`), and higher degrees pass to the
  killing model `KE (ratKillMap B b₀ c)`, which satisfies `KH _ _ (c + 1)` (`step_bijective`);
* **`ratUnitHomologyIso`**: `RatUnitHomologyIso` holds (the unit is `ℚ`-homologically
  `N`-connected for every `N`).
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet SSet.modelCategoryQuillen StableAdams.ArithmeticFractureSquare.BKRational

/-- The killing hypotheses at level `c`. -/
def KH (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) (c : ℕ) : Prop :=
  Subsingleton B.π₀ ∧ (∀ j < c + 1, ∀ y, Subsingleton (KanCx.π B (j + 1) y)) ∧
    ∀ k, UniquelyDivisible (KanCx.π B (k + 2) b₀)

lemma bijective_of_subsingleton_π {α β : Type*} [Subsingleton α] [Subsingleton β] (g : α → β)
    (a : α) : Function.Bijective g :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨a, Subsingleton.elim _ _⟩⟩

/-- Low degrees: both sides are trivial. -/
lemma low_bijective (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) (c : ℕ) (h : KH B b₀ c) (m : ℕ)
    (hm : m ≤ c + 1) :
    letI := kanComplex_ratCompletion B b₀
    Function.Bijective (KanCx.mapπ (ratCompletionUnit B) rfl :
      KanCx.π B m b₀ → KanCx.π _ m ((ratCompletionUnit B).app _ b₀)) := by
  let _ := kanComplex_ratCompletion B b₀
  obtain ⟨h0, hc, -⟩ := h
  have hY := reducedHomology_vanish_of_connected B b₀ h0 (c + 1) hc
  obtain ⟨t0, tj⟩ := ratCompletion_connected B b₀ (c + 1) (by omega) hY
  rcases m with _ | j
  · have : Subsingleton (KanCx.π B 0 b₀) := (Milnor.π0Equiv b₀).injective.subsingleton
    have : Subsingleton (KanCx.π (ratCompletion B) 0 ((ratCompletionUnit B).app _ b₀)) :=
      (Milnor.π0Equiv _).injective.subsingleton
    exact bijective_of_subsingleton_π _ 1
  · have := hc j (by omega) b₀
    have := tj j (by omega) ((ratCompletionUnit B).app _ b₀)
    exact bijective_of_subsingleton_π _ 1

/-- **The killing model satisfies the killing hypotheses one level up.** -/
theorem kh_kill (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) (c : ℕ) (h : KH B b₀ c) :
    letI : Fibration (kPq (kG B c)) := fibration_Pq (hG0 c (kG_homology B c))
    KH (KE (ratKillMap B b₀ c : B ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U (kG B c)))
      (kpt c (kG_homology B c) (ratKillMap B b₀ c) b₀) (c + 1) := by
  let _ : Fibration (kPq (kG B c)) := fibration_Pq (hG0 c (kG_homology B c))
  obtain ⟨h0, hc, hd⟩ := h
  let f : B ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U (kG B c) := ratKillMap B b₀ c
  have hf := bijective_mapπ_ratKillMap B b₀ c h0 hc (hd c)
  have hE0 := kE_connected c (kG_homology B c) f b₀ h0
  have hE : ∀ j ≤ c + 1, Subsingleton (KanCx.π (KE f) (j + 1)
      (kpt c (kG_homology B c) f b₀)) := fun j hj =>
    subsingleton_π_kE c (kG_homology B c) f b₀ (fun j hj => hc j hj b₀) hf j hj
  refine ⟨hE0, fun j hj y => subsingleton_π_of_basepoint hE0 _ y j (hE j (by omega)), fun k => ?_⟩
  rcases Nat.lt_or_ge k (c + 1) with hk | hk
  · have := hE (k + 1) (by omega)
    exact uniquelyDivisible_of_subsingleton _
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + c + 1 := ⟨k - (c + 1), by omega⟩
    have hb := bijective_mapπ_kq c (kG_homology B c) f b₀ k'
    exact (hd (k' + c + 1)).of_mulEquiv
      (MulEquiv.ofBijective (KanCx.mapπHom (n := k' + c + 2) (kq f) rfl) hb)

/-- **The unit is bijective on every homotopy group** under the killing hypotheses. -/
theorem tower_bijective (d : ℕ) : ∀ (c : ℕ) (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌),
    KH B b₀ c → ∀ m ≤ c + 1 + d,
      letI := kanComplex_ratCompletion B b₀
      Function.Bijective (KanCx.mapπ (ratCompletionUnit B) rfl :
        KanCx.π B m b₀ → KanCx.π _ m ((ratCompletionUnit B).app _ b₀)) := by
  induction d with
  | zero => exact fun c B _ b₀ h m hm => low_bijective B b₀ c h m hm
  | succ d ih =>
    intro c B _ b₀ h m hm
    let _ := kanComplex_ratCompletion B b₀
    rcases Nat.lt_or_ge (c + 1) m with hlt | hle
    · rcases Nat.lt_or_ge (c + 2) m with hlt' | hle'
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + c + 3 := ⟨m - (c + 3), by omega⟩
        let _ : Fibration (kPq (kG B c)) := fibration_Pq (hG0 c (kG_homology B c))
        let f : B ⟶ StableAdams.ArithmeticFractureSquare.BKCompleteness.U (kG B c) := ratKillMap B b₀ c
        have hK := kh_kill B b₀ c h
        let _ := kanComplex_ratCompletion (KE f) (kpt c (kG_homology B c) f b₀)
        have hE := ih (c + 1) (KE f) (kpt c (kG_homology B c) f b₀) hK (k + c + 3) (by omega)
        exact step_bijective c (kG_homology B c) f b₀ h.1 k hE
      · obtain rfl : m = c + 2 := by omega
        exact bijective_mapπ_ratCompletionUnit B b₀ c h.1 h.2.1 (h.2.2 c)
    · exact low_bijective B b₀ c h m hle

/-- Unique divisibility does not depend on the base vertex of a connected Kan complex. -/
theorem uniquelyDivisible_basepoint {X : SSet.{u}} [KanComplex X] (h0 : Subsingleton X.π₀)
    (x y : X _⦋0⦌) (n : ℕ) (h : UniquelyDivisible (KanCx.π X (n + 1) x)) :
    UniquelyDivisible (KanCx.π X (n + 1) y) := by
  have := pathConnectedSpace_realization x h0
  have h1 : UniquelyDivisible (HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj X) (realPt X x)) :=
    h.of_mulEquiv (realPiMulEquiv X x n).symm
  have h2 : UniquelyDivisible (HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj X) (realPt X y)) :=
    h1.of_mulEquiv (StableAdams.ArithmeticFractureSquare.Serre.basepointChangeMulEquiv
      (PathConnectedSpace.somePath (realPt X x) (realPt X y)) (n + 1)).symm
  exact h2.of_mulEquiv (realPiMulEquiv X y n)

/-- **The unit of a simply connected rational Kan complex is bijective on homotopy groups at every
vertex.** -/
theorem ratCompletionUnit_bijective (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌)
    (h0 : Subsingleton Y.π₀) (h1 : ∀ y, Subsingleton (KanCx.π Y 1 y))
    (hk : ∀ k, UniquelyDivisible (KanCx.π Y (k + 2) y₀)) (x : Y _⦋0⦌) (m : ℕ) :
    letI := kanComplex_ratCompletion Y y₀
    Function.Bijective (KanCx.mapπ (ratCompletionUnit Y) rfl :
      KanCx.π Y m x → KanCx.π _ m ((ratCompletionUnit Y).app _ x)) := by
  have hj : ∀ j < 0 + 1, ∀ y, Subsingleton (KanCx.π Y (j + 1) y) := fun j hj y => by
    obtain rfl : j = 0 := by omega
    exact h1 y
  have hx : KH Y x 0 := ⟨h0, hj, fun k => uniquelyDivisible_basepoint h0 y₀ x (k + 1) (hk k)⟩
  exact tower_bijective m 0 Y x hx m (by omega)

/-- **`RatUnitHomologyIso`**: the unit of every simply connected Kan complex with uniquely
divisible higher homotopy groups is a rational homology isomorphism. -/
theorem ratUnitHomologyIso : RatUnitHomologyIso.{u} := by
  intro Y _ y₀ h0 h1 hk
  let _ := kanComplex_ratCompletion Y y₀
  have hY := reducedHomology_vanish_of_simplyConnected Y y₀ h0 h1
  obtain ⟨t0, -, -⟩ := ratCompletion_simplyConnected_rational Y y₀ hY
  have hconn : ∀ N, IsConnectedMap N (ratCompletionUnit Y) := fun N =>
    { surjective_π₀ := fun a => ⟨π₀.mk y₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x _ => ratCompletionUnit_bijective Y y₀ h0 h1 hk x (k + 1)
      surjective_π := fun k x _ => (ratCompletionUnit_bijective Y y₀ h0 h1 hk x (k + 1)).2 }
  intro n
  exact (StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u} (n + 1)
    (ratCompletionUnit Y) (hconn (n + 1))).isIso n (by omega)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
