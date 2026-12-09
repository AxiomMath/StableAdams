module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Restriction
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberLaws
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.RightUnit
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})

theorem mayOperatorBarFiberRanks_zero {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s 0)).n) :
    mayOperatorBarFiberRanks X s 0 j = [(mayOperatorBarGrade X s).1 j.succ] := by
  let b := mayOperatorBarTagAt X s 0
  let d := mayOperatorBarSkip X s 0
  have hd : d = 𝟙 b := mayOperatorBarSkip_zero X s
  let rank : Fin (ULift.down b).n → ℕ := fun k ↦ (mayOperatorBarGrade X s).1 k.succ
  let fibre := fun e : b ⟶ b ↦ fibL (fun k : Fin (ULift.down b).n ↦ (PicardOverBase.base.map e).toFun k.succ) j.succ
  exact (congrArg (fun e ↦ (fibre e).map rank) hd).trans
    (congrArg (fun l ↦ l.map rank) (fib_succ j))

variable [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

set_option maxHeartbeats 1000000 in
private theorem operator_identity_single {q : ℕ} {is : List ℕ} {k : ℕ} (hk : is = [k])
    (g : C(simplexParameter q, SM X is.sum)) (hg : ∀ t, g t = 1) :
    HEq (maySingularPowerOperatorOfSimplex X (𝟙 ⦋q⦌) is g)
      (ρ_ (asCofSpectrum (ptCotensor (Δ[q] : SSet.{0}) (maySingularPower (smallPointed X) k)))).hom := by
  subst is
  apply heq_of_eq
  let A := maySingularPower (smallPointed X) k
  let L := (Δ[q] : SSet.{0})
  let θ : SimplexCategory.Hom ⦋q⦌ ⦋q⦌ := 𝟙 ⦋q⦌
  have hM : SSet.stdSimplex.{0}.map θ = 𝟙 L := SSet.stdSimplex.map_id _
  have hc : g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩ =
      ContinuousMap.const (simplexParameter q) 1 :=
    ContinuousMap.ext fun t ↦ hg _
  change orderedCofibrantRestriction (SSet.stdSimplex.{0}.map θ) [A] ≫
    maySingularPowerOperator X [k] (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩) = _
  rw [hM, orderedCofibrantRestriction_id, Category.id_comp, hc]
  let F := smashMap (𝟙 (plus.obj L)) (maySingularPowerFold (smallPointed X) [k]) ≫
    maySingularPowerFamily X (ContinuousMap.const (simplexParameter q) (1 : SM X k))
  exact cofibrantOrderedAction_eq_rightUnit L A F (orderedAction_power_one X q k)

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)] in
private theorem cast_family_one {q a b : ℕ} (h : a = b) (g : C(simplexParameter q, SM X a))
    (hg : ∀ t, g t = 1) :
    ∀ t, (h ▸ g : C(simplexParameter q, SM X b)) t = 1 := by
  subst b
  exact hg

theorem mayOperatorBarFiberArrow_ident {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s 0)).n) :
    HEq (mayOperatorBarFiberArrow X (𝟙 ⦋q⦌) s j)
      (ρ_ (asCofSpectrum (ptCotensor (Δ[q] : SSet.{0})
        (maySingularPower (smallPointed X) ((mayOperatorBarGrade X s).1 j.succ))))).hom := by
  apply operator_identity_single X (mayOperatorBarFiberRanks_zero X s j)
  exact cast_family_one X _ _ (mayOperatorBarFiberLabel_ident X s j)

end StableAdams.EvenPicardSpectrum.MayRectification
