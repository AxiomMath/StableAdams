module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyInjective
public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.EvaluationEqualizer
import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational completion unit is onto in homological degrees `≤ 2`

Let `Y` be a simplicial set with a vertex whose reduced `ULift ℚ`-homology vanishes in degrees
`≤ 1` and `Z = resolution A_ℚ Y`. The evaluation `ev₀ : Tot Z ⟶ Z^0` factors as
`Tot Z ⟶ Tot_0 Z ≅ Map(Δ[0], Z^0) ≅ Z^0` (`totEv0_eq_stage`); `Tot Z ⟶ Tot_0 Z` is
`3`-connected (`isConnectedMap_totToTotS_Qu`), hence a rational homology isomorphism in
degrees `< 3` (relative Hurewicz, `piToHomologyConnectivity`). By
`epi_homologyMap_completionUnit_iff_mono_totEv0` the unit is then onto on `H_n(−; ℚ)` for
`n ≤ 2` (`epi_homologyMap_ratCompletionUnit_of_le_two`).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-- `H_n` of an isomorphism is an isomorphism. -/
instance isIso_homologyMap_of_isIso {C : Type*} [Category C] [Preadditive C]
    [HasCoproducts.{u} C] [CategoryWithHomology C] {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f]
    (R : C) (n : ℕ) : IsIso (SSet.homologyMap f R n) :=
  ⟨⟨SSet.homologyMap (inv f) R n, by rw [← SSet.homologyMap_comp, IsIso.hom_inv_id,
      SSet.homologyMap_id], by rw [← SSet.homologyMap_comp, IsIso.inv_hom_id,
      SSet.homologyMap_id]⟩⟩

/-- `ev₀ = (Tot Z ⟶ Tot_0 Z) ≫ (Tot_0 Z ≅ Map(Δ[0], Z^0)) ≫ (Map(Δ[0], Z^0) ≅ Z^0)`. -/
theorem totEv0_eq_stage (Z : CosimplicialObject SSet.{u}) :
    totEv0 Z = (totToTotS 0).app Z ≫ totStageTop Z 0 ≫ mapSEval (Z.obj ⦋0⦌) := by
  ext r z : 4
  change ((SplitAugmentedTot.Core.sec r.unop ≫ (z : cyl.obj r.unop ⟶ Z).app ⦋0⦌)).app r
      (SSet.stdSimplex.objEquiv.symm (𝟙 r.unop)) =
    ((z : cyl.obj r.unop ⟶ Z).app ⦋0⦌).app r
      (SSet.stdSimplex.objEquiv.symm (𝟙 r.unop), _)
  exact congrArg (((z : cyl.obj r.unop ⟶ Z).app ⦋0⦌).app r)
    (Prod.ext rfl (Subsingleton.elim (α := (Δ[0] : SSet.{u}).obj r) _ _))

/-- `H_n(ev₀; ℚ)` is an isomorphism in degrees `n < 3` when the reduced rational homology of `Y`
vanishes in degrees `≤ 1`. -/
theorem isIso_homologyMap_totEv0_of_lt_three (Y : SSet.{u}) (y₀ : Y _⦋0⦌)
    (hY : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k)) (n : ℕ) (hn : n < 3) :
    IsIso (SSet.homologyMap (totEv0 (resolution AQ.{u} Y)) QMod.{u} n) := by
  let Z := resolution AQ.{u} Y
  let _ : KanComplex (Tot.obj Z) := kanComplex_ratCompletion Y y₀
  let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀)) 0
  have hconn := isConnectedMap_totToTotS_Qu Y y₀ 1 le_rfl hY 0
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u} 3
    ((totToTotS 0).app Z) hconn
  have h1 : IsIso (SSet.homologyMap ((totToTotS 0).app Z) QMod.{u} n) := hH.isIso n hn
  have h2 : IsIso (SSet.homologyMap (totStageTop Z 0) QMod.{u} n) := inferInstance
  have h3 : IsIso (SSet.homologyMap (mapSEval (Z.obj ⦋0⦌)) QMod.{u} n) := by
    have : IsIso (mapSEval (Z.obj ⦋0⦌)) := (mapSZeroIso (Z.obj ⦋0⦌)).isIso_hom
    infer_instance
  rw [totEv0_eq_stage, SSet.homologyMap_comp, SSet.homologyMap_comp]
  infer_instance

/-- **The rational completion unit is onto in degrees `≤ 2`** for every simplicial set `Y` with a
vertex whose reduced rational homology vanishes in degrees `≤ 1`. -/
theorem epi_homologyMap_ratCompletionUnit_of_le_two (Y : SSet.{u}) (y₀ : Y _⦋0⦌)
    (hY : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k)) (n : ℕ) (hn : n ≤ 2) :
    Epi (SSet.homologyMap (ratCompletionUnit Y) QMod.{u} n) := by
  have := isIso_homologyMap_totEv0_of_lt_three Y y₀ hY n (by omega)
  exact (epi_homologyMap_completionUnit_iff_mono_totEv0 Qu.{u} Y n).2 inferInstance

end StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-- **Finite-stage form of the injectivity of `H_n(ev₀)`.** If the reduced rational homology of
`Y` vanishes in degrees `≤ 1` and `n < s + 3`, then `H_n(ev₀ : Tot Z ⟶ Z^0)` is injective iff the
restriction `Tot_s Z ⟶ Tot_0 Z` is injective on `H_n(−; ℚ)` (`Tot Z ⟶ Tot_s Z` is
`(s + 3)`-connected, then relative Hurewicz). -/
theorem mono_totEv0_iff_mono_totSRestr (Y : SSet.{u}) (y₀ : Y _⦋0⦌)
    (hY : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k)) (n s : ℕ) (hns : n < s + 3) :
    Mono (SSet.homologyMap (totEv0 (resolution AQ.{u} Y)) QMod.{u} n) ↔
      Mono (SSet.homologyMap ((totSRestr (Nat.zero_le s)).app (resolution AQ.{u} Y))
        QMod.{u} n) := by
  let Z := resolution AQ.{u} Y
  let _ : KanComplex (Tot.obj Z) := kanComplex_ratCompletion Y y₀
  let _ := totS_kanComplex (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀)) s
  have hconn := isConnectedMap_totToTotS_Qu Y y₀ 1 le_rfl hY s
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u}
    (1 + s + 2) ((totToTotS s).app Z) hconn
  have h1 : IsIso (SSet.homologyMap ((totToTotS s).app Z) QMod.{u} n) := hH.isIso n (by omega)
  have h2 : IsIso (SSet.homologyMap (totStageTop Z 0 ≫ mapSEval (Z.obj ⦋0⦌)) QMod.{u} n) := by
    have : IsIso (mapSEval (Z.obj ⦋0⦌)) := (mapSZeroIso (Z.obj ⦋0⦌)).isIso_hom
    infer_instance
  have hfac : totEv0 Z = (totToTotS s).app Z ≫ (totSRestr (Nat.zero_le s)).app Z ≫
      (totStageTop Z 0 ≫ mapSEval (Z.obj ⦋0⦌)) := totEv0_eq_stage Z
  change Mono (SSet.homologyMap (totEv0 Z) QMod.{u} n) ↔ _
  rw [hfac, SSet.homologyMap_comp, SSet.homologyMap_comp]
  set a := SSet.homologyMap ((totToTotS s).app Z) QMod.{u} n
  set b := SSet.homologyMap ((totSRestr (Nat.zero_le s)).app Z) QMod.{u} n
  set c := SSet.homologyMap (totStageTop Z 0 ≫ mapSEval (Z.obj ⦋0⦌)) QMod.{u} n
  constructor
  · intro hm
    have : Mono (b ≫ c) := by
      have e : b ≫ c = inv a ≫ (a ≫ b ≫ c) := by simp
      rw [e]
      infer_instance
    exact mono_of_mono b c
  · intro hm
    infer_instance

end StableAdams.ArithmeticFractureSquare.BKCompleteness.HomologyConvergence
