module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.ColoredPath
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.FamilyNaturality

@[expose] public section

open CategoryTheory Opposite Simplicial SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.FreeChain
open StableAdams.SmashingLocalization StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

set_option backward.isDefEq.respectTransparency false

attribute [local instance] symSimplicial

open private RankBar RankChain RankLaws dimension from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
open private source_bound from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.ColoredPath
open private labelSing simplexParameterMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open private smallChain from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.LabelChainRestriction
open private assembleSingMap from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex

variable (X : PtSSet.{1}) (m : ℕ)
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem assembledLabel_restricted_at (D : TopCat.{1}) {K : SSet.{0}}
    (F : ∀ {p : ℕ}, C(simplexParameter p, D) → ((Δ[p] : SSet.{0}) ⟶ K))
    (res : ∀ {p q : ℕ} (σ : ⦋q⦌ ⟶ ⦋p⦌) (g : C(simplexParameter p, D)),
      SSet.stdSimplex.map σ ≫ F g = F (g.comp (simplexParameterMap σ)))
    {n q : ℕ} (g : C(simplexParameter n, D)) (t : (Δ[n] : SSet.{0}) _⦋q⦌) :
    let σ := SSet.stdSimplex.objEquiv t
    ((assembleSingMap D K F res).app (op ⦋q⦌)
      ((D.toSSetObjEquivSet (op ⦋q⦌)).symm (g.comp (simplexParameterMap σ)))).down =
      (F g).app (op ⦋q⦌) t := by
  let σ := SSet.stdSimplex.objEquiv t
  change SSet.yonedaEquiv
    (F ((D.toSSetObjEquivSet (op ⦋q⦌)) ((D.toSSetObjEquivSet (op ⦋q⦌)).symm (g.comp (simplexParameterMap σ))))) =
      (F g).app (op ⦋q⦌) t
  rw [Equiv.apply_symm_apply, ← res σ g, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  exact congrArg ((F g).app (op ⦋q⦌)) (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv t)

private theorem label_restricted_at {n q : ℕ} (g : C(simplexParameter n, SM X (m+1)))
    (t : (Δ[n] : SSet.{0}) _⦋q⦌) :
    let σ := SSet.stdSimplex.objEquiv t
    ((nativePositiveEnrichedSingMap X m).app (op ⦋q⦌)
      (labelSing X m q (g.comp (simplexParameterMap σ)))).down =
      (nativePositiveEnrichedLabel X g).app (op ⦋q⦌) t :=
  assembledLabel_restricted_at (TopCat.of (SM X (m+1))) (nativePositiveEnrichedLabel X (m := m))
    (nativePositiveEnrichedLabel_restriction X) g t

/-- The actual cotensor parameter in standard-simplex coordinates. -/
abbrev nativeMayMixedRankPathParameterAt {n q : ℕ} (c : RankChain X m n)
    (colour : Fin (n+1) →o Fin 2) (a b : Binerve.T.{0} n)
    (x : (a ⟶[SSet.{0}] b) _⦋q⦌) : (Δ[(c.obj a.as.down).objDown.1.unop.len] : SSet.{0}) _⦋q⦌ :=
  (mayCotensorPathParameter (dimension X m c) (colour.comp OrderHom.id.uliftLeftMap)
    a.as b.as).app (op ⦋q⦌) x

/-- A restricted arrow of the lowered rank chain reads the same
parameter of the actual native spectrum label family. -/
theorem nativeMaySmallRankChainLabel_read {n q d : ℕ} (laws : RankLaws X m)
    (s : (RankBar X m) _⦋n⦌) {a r : Fin (n + 1)} (har : a ≤ r)
    (τ : ⦋q⦌ ⟶ ⦋n⦌) (g : C(simplexParameter d, SM X (m+1)))
    (t : (Δ[d] : SSet.{0}) _⦋q⦌)
    (read : (nativeMayRankIntervalLabel X s (homOfLE har)).comp (simplexParameterMap τ) =
      g.comp (simplexParameterMap (SSet.stdSimplex.objEquiv t))) :
    (lvlMap τ).map ((smallChain X laws s).map (homOfLE har)) =
      (nativePositiveEnrichedLabel X g).app (op ⦋q⦌) t := by
  refine (nativeMayRawInterval_restricted X laws s har τ).trans ?_
  let label (f : C(simplexParameter q, SM X (m+1))) :=
    ((nativePositiveEnrichedSingMap X m).app (op ⦋q⦌) (labelSing X m q f)).down
  exact (congrArg label read).trans (label_restricted_at X m g t)

private theorem read_diagonal {n : ℕ} (laws : RankLaws X m) (p : (RankBar X m) _⦋n⦌) :
    (nativeMayRawRankActionDiagonal laws).app (op ⦋n⦌) p = nativeMayRawRankLabelChain laws p := by
  dsimp only [nativeMayRawRankActionDiagonal, Opposite.unop_op]
  rfl

/-- The small action chain on a subdivision simplex reads its actual
first-vertex simplex before lowering. -/
theorem nativeMaySubdividedSmallLabelChain_eq {n : ℕ} (laws : RankLaws X m) (c : RankChain X m n) :
    nativeMaySubdividedSmallLabelChain X m laws c =
      smallChain X laws ((firstVertexMap (RankBar X m)).app (op ⦋n⦌) c) := by
  unfold nativeMaySubdividedSmallLabelChain
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  let s := (firstVertexMap (RankBar X m)).app (op ⦋n⦌) c
  change (nativeMayRawRankActionDiagonal laws).app (op ⦋n⦌) s ⋙ nativeMayLowerLevel NativeCofSpectrum n =
    nativeMayRawRankLabelChain laws s ⋙ nativeMayLowerLevel NativeCofSpectrum n
  rw [read_diagonal X m]

end StableAdams.EvenPicardSpectrum.MayRectification
