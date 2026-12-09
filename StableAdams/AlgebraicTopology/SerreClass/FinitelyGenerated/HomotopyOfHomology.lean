module

public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.HomotopyOfHomologyStatement
public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import Mathlib.RingTheory.RegularLocalRing.Defs
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.AlgebraicTopology.Postnikov.ConnectedCover
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.SerreFibration.MappingPathHomotopyEquiv
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.PostnikovStage
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SerreSpectralSequence
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite integral homology implies finitely generated higher homotopy

**`finiteHomotopyOfFiniteIntegralHomology : FiniteHomotopyOfFiniteIntegralHomology.{u}`**
(arbitrary universe `u`, the actual `PtSp` carrier and base point,
`SimplyConnectedSpace`, `T2Space`, `Topology.CWComplex Set.univ`, degreewise
`Module.Finite ℤ (singH (ULift.{u} ℤ) _ n)`, conclusion `Module.Finite ℤ (Additive π_{k+2})` for
every `k`).

Proof: strong induction on
`k`. Given `π_{j+2}` finitely generated for `j < k`, the connected cover `Z⟨k + 2⟩ = Cov hZ hab k`
is the fibre of the Serre fibration `M_u → P_{k+1}` (`totProj`), whose base has finitely generated
homology (`fg_singH_P`) and whose total space is homotopy equivalent to `Z`
(`mappingPathHomotopyEquiv`). The fibre has `H_0` finitely generated and `H_b = 0` for
`0 < b < k + 2` (`subsingleton_singH_of_connected`), so `fg_fibre` gives `H_{k+2}(Cov)`
finitely generated. The universe-`u` Hurewicz isomorphism `hurewiczU` (coefficients `KZ = ULift ℤ`,
target definitionally `mathlibH KZ`) gives `π_{k+2}(Cov)`, and `coverMap` is bijective on `π_{k+2}`.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.PostnikovTower
  StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.ConnectedCover HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped Topology Topology.Homotopy

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

instance isNoetherianRing_uliftInt : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm

instance fact_fg_uliftInt : Fact (AddGroup.FG (ULift.{u} ℤ)) :=
  ⟨fg_of_addEquiv ULift.ringEquiv.symm.toAddEquiv ((fg_iff_moduleFinite).2 inferInstance)⟩

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] [SimplyConnectedSpace Z] {z₀ : Z}
  (hZ : Telescope.HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

include hZ hab in

/-- **The connected-cover step**: `π_{k+2}(Z)` is finitely generated if the lower ones are. -/
theorem fg_coef_step (hH : ∀ n, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of Z) n)) (k : ℕ)
    (hπ : ∀ j < k, AddGroup.FG (Coef (z₀ := z₀) j)) : AddGroup.FG (Coef (z₀ := z₀) k) := by
  let p : TopCat.of (Tot hZ hab k) ⟶ P hZ hab (k + 1) := TopCat.ofHom (totProj hZ hab k)
  have : Fibration (TopCat.toSSet.map p) :=
    StableAdams.ArithmeticFractureSquare.SerreSingularTransport.isKanFibration_toSSet_map p (isSerreFibration_totProj hZ hab k)
  have := pathConnected_P hZ hab (k + 1)
  have := simplyConnected_P hZ hab (k + 1) (by omega)
  have hB := fg_singH_P (ULift.{u} ℤ) hZ hab k hπ
  have hX : AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of (Tot hZ hab k)) (k + 2)) :=
    (fg_singH_iff_of_kanW (ULift.{u} ℤ) (TopCat.ofHom (totPr hZ hab k))
      (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv
        (mappingPathHomotopyEquiv (uC hZ hab k))) (k + 2)).2 (hH (k + 2))
  have : PathConnectedSpace (Cov hZ hab k) := pathConnectedSpace_Cov hZ hab k
  have hF : ∀ b < k + 2, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of (Cov hZ hab k)) b) := by
    intro b hb
    rcases Nat.eq_zero_or_pos b with rfl | hb0
    · exact fg_singH_zero (ULift.{u} ℤ) fact_fg_uliftInt.out (TopCat.of (Cov hZ hab k))
    · have := subsingleton_singH_of_connected (ULift.{u} ℤ) (TopCat.of (Cov hZ hab k)) (k + 2)
        (fun y j hj => subsingleton_homotopyGroup_Cov_lt hZ hab k y (j + 1) hj)
        hb0.ne' (by omega)
      exact fg_of_subsingleton
  have hC : AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of (Cov hZ hab k)) (k + 2)) :=
    fg_fibre (ULift.{u} ℤ) p (base hZ hab (k + 1)) (k + 2) (fun a _ => hB a) hX hF
  have hC' : FGM (mathlibH AbelianPresentation.KZ.{u} (TopCat.of (Cov hZ hab k)) (k + 2)) :=
    (fg_singH_iff_mathlibH AbelianPresentation.KZ.{u} _ _).1 hC
  let e := AbelianPresentation.hurewiczU (X := Cov hZ hab k) (x := covBase hZ hab k) (n := k)
    (fun j hj => subsingleton_homotopyGroup_Cov_lt hZ hab k _ j hj)
  have hπC : AddGroup.FG (Additive (π_ (k + 2) (Cov hZ hab k) (covBase hZ hab k))) :=
    fg_of_addEquiv e.symm hC'
  let φ := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (k + 2)) (ConnectedCover.coverMap hZ hab k)
    (rfl : ConnectedCover.coverMap hZ hab k (covBase hZ hab k) = z₀)) (bijective_map_coverMap hZ hab k (k + 2) le_rfl)
  exact fg_of_addEquiv (MulEquiv.toAdditive φ) hπC

/-- **The transferred Serre finite-generation theorem.** -/
theorem finiteHomotopyOfFiniteIntegralHomology : FiniteHomotopyOfFiniteIntegralHomology.{u} := by
  intro X _ _ _ hH
  have hZ : Telescope.HasPointedCWType X.carrier X.base :=
    CWCat.hasPointedCWType_of_cw inferInstance X.base
  have hab : ∀ a b : π_ 1 X.carrier X.base, a * b = b * a := fun a b => by
    have : Subsingleton (π_ 1 X.carrier X.base) := subsingleton_pi1
    exact Subsingleton.elim _ _
  have hH' : ∀ n, AddGroup.FG (singH (ULift.{u} ℤ) (TopCat.of X.carrier) n) :=
    fun n => (fg_iff_moduleFinite).2 (hH n)
  have key : ∀ k, AddGroup.FG (Coef (z₀ := X.base) k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih => exact fg_coef_step hZ hab hH' k ih
  exact fun k => (fg_iff_moduleFinite).1 (key k)

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
