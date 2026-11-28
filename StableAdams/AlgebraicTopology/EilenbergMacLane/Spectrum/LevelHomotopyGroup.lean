module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.MooreHomotopyAdditive
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.KanComplex
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.HomologyIso
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal homology and homotopy group of the `HM` levels

* `mooreZeroHomologyIso`, `vecOneEquiv`: `H_0(N G_0) ≅ (N G_0)_0 ≅ Vec M 𝟏 ≃ M`;
* **`altValueIso M n : H_n(alt G_n) ≅ H_0(alt G_0)`**, iterating the suspension isomorphism;
* **`mooreValueEquiv M n : H_n(N G_n) ≃+ M`**;
* **`levelHomotopyAddEquiv M k : π_{k+1}(|∇(HM)(k+1)|, ∗) ≃+ M`** (written additively), a group isomorphism: the
  Kan–cubical group comparison `kanCubicalMulEquivBaseline` (at the realized base point,
  `theta_basePt_eq`), the additive Moore identification `homotopyAddEquiv`, and `mooreValueEquiv`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel

variable (M : Type) [AddCommGroup M]

/-- `H_0(N G_0) ≅ (N G_0)_0` (the differential `N_1 → N_0` vanishes since `N_1 = 0`). -/
def mooreZeroHomologyIso : (moore (levelModule M 0)).homology 0 ≅ (moore (levelModule M 0)).X 0 :=
  ((moore (levelModule M 0)).isoHomologyπ 1 0 (ChainComplex.prev ℕ 0)
      ((isZero_moore_level_zero M 0).eq_of_src _ _)).symm ≪≫
    (moore (levelModule M 0)).iCyclesIso 0 0 ChainComplex.next_nat_zero
      ((moore (levelModule M 0)).shape _ _ (by simp))

/-- `(N G)_0 ≃ G_0`. -/
def mooreZeroEquiv (G : SimplicialObject (ModuleCat.{0} ℤ)) : (moore G).X 0 ≃+ G _⦋0⦌ :=
  (LinearEquiv.ofBijective (mooreIncl G 0) ⟨mooreIncl_injective G 0, mooreIncl_zero_surjective G⟩).toAddEquiv

/-- `Vec M 𝟏 ≃+ M`, `v ↦ v(1)`. -/
def vecOneEquiv : Vec M (FinPt.of 1) ≃+ M where
  toFun v := v.1 1
  invFun m := ⟨fun j => if j = 0 then 0 else m, by simp⟩
  left_inv v := Subtype.ext (funext fun j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · simp [v.2]
    · rw [Subsingleton.elim j' 0]; simp)
  right_inv m := by simp
  map_add' _ _ := rfl

/-- **`H_n(alt G_n) ≅ H_0(alt G_0)`** by the suspension isomorphisms. -/
def altValueIso (n : ℕ) : ((alternatingFaceMapComplex _).obj (levelModule M n)).homology n ≅
    ((alternatingFaceMapComplex _).obj (levelModule M 0)).homology 0 := by
  induction n with
  | zero => exact Iso.refl _
  | succ n ih => exact susHomologyIso M n n ≪≫ ih

/-- **`H_n(N G_n) ≃+ M`.** -/
def mooreValueEquiv (n : ℕ) : (moore (levelModule M n)).homology n ≃+ M :=
  (((mooreHE (levelModule M n)).toHomologyIso n ≪≫ altValueIso M n ≪≫
      ((mooreHE (levelModule M 0)).toHomologyIso 0).symm ≪≫ mooreZeroHomologyIso M).toLinearEquiv.toAddEquiv).trans
    ((mooreZeroEquiv (levelModule M 0)).trans (vecOneEquiv M))

/-! ### The realized level -/

/-- Group isomorphism of homotopy groups at equal base points. -/
def homotopyGroupCongr {X : Type*} [TopologicalSpace X] (k : ℕ) {t t' : X} (h : t = t') :
    HomotopyGroup (Fin (k + 1)) X t ≃* HomotopyGroup (Fin (k + 1)) X t' := by
  subst h; exact MulEquiv.refl _

theorem theta_basePt_eq (K : SSet.{0}) [SSet.KanComplex K] (x : K _⦋0⦌) :
    StableAdams.GammaSpaceHomotopyTheory.Models.theta.hom.app K (KanCubical.basePt K x) = RealizationPiZero.vertex x := by
  have h := (KanCubical.unitB_app_eq K x).symm.trans (unit_vertex_eq K x)
  exact TopCat.toSSetObj₀Equiv.symm.injective h

/-- The base vertex of the level, as a vertex of the underlying simplicial set. -/
abbrev levelPt (n : ℕ) : (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel n)) _⦋0⦌ :=
  (((gammaSpace M).nablaLevel n).obj (op ⦋0⦌)).point

/-- The Kan–cubical group comparison at the realized base point of the level. -/
def levelCubicalMulEquiv (k : ℕ) :
    KanCx.π (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel (k + 1))) (k + 1) (levelPt M (k + 1)) ≃*
      HomotopyGroup (Fin (k + 1)) (realLevel M (k + 1)) (PtSSet.realBase ((gammaSpace M).nablaLevel (k + 1))) :=
  (KanCubical.kanCubicalMulEquivBaseline (PtSSet.toSSet.obj ((gammaSpace M).nablaLevel (k + 1)))
      (levelPt M (k + 1)) k).trans
    (homotopyGroupCongr k ((theta_basePt_eq _ (levelPt M (k + 1))).trans
      (realBase_eq_vertex ((gammaSpace M).nablaLevel (k + 1))).symm))

/-- **`π_{k+1}(|∇(HM)(k+1)|, ∗) ≃+ M`**, a group isomorphism. -/
def levelHomotopyAddEquiv (k : ℕ) :
    Additive (HomotopyGroup (Fin (k + 1)) (realLevel M (k + 1)) (PtSSet.realBase ((gammaSpace M).nablaLevel (k + 1))))
      ≃+ M :=
  (MulEquiv.toAdditive (levelCubicalMulEquiv M k).symm).trans
    ((homotopyAddEquiv (levelModule M (k + 1)) k).trans (mooreValueEquiv M (k + 1)))

end StableAdams.ConnectiveComplexKTheory.HZ
