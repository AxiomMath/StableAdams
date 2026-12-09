module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredInterval
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Multiplicativity
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.Prefix
public import Batteries.Tactic.OpenPrivate
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.ColoredIntervalVertical
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IdentityFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceInterval
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.CoherentNerve

@[expose] public section

attribute [local irreducible] StableAdams.SmashingLocalization.symSimplicial

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SectionedFibrationClassification.FreeChain (Gap)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private dimension from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.ActionHomotopy.CrossingEvaluation

attribute [local instance] symSimplicial

private abbrev RankChain (X : PtSSet.{1}) (m n : ℕ) :=
  ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X) (m : ℕ)

private abbrev pure {n : ℕ} (c : RankChain X m n) :=
  (firstVertexMap (selfEqRankSing X (m + 1)) ≫
    nativeMayRawRankAction m (nativeMayRawRankAction_laws X m)).app (op ⦋n⦌) c

private abbrev ordinary {n : ℕ} (c : RankChain X m n) :=
  (nativeMayRawRankCoherent X h (m + 1)).app (op ⦋n⦌) c

private abbrev prefixFamily {n : ℕ} (c : RankChain X m n) {a r : Fin (n + 1)} (har : a ≤ r) :=
  maySingularPowerFamily X (nativeMayRankStrictPrefix X (m + 1) c har)

private abbrev sourceIntervalFamily {n : ℕ} (c : RankChain X m n)
    {a z r : Fin (n + 1)} (haz : a ≤ z) (hzr : z ≤ r) :=
  maySingularPowerFamily X (nativeMayRankSourceInterval X (m + 1) c haz hzr)

private abbrev bareSplit {n : ℕ} (c : RankChain X m n) (colour : Fin (n + 1) →o Fin 2)
    (a b : T.{0} n) (r : Gap a.as.down b.as.down) :=
  nativeMayMixedRankInterval X (nativeMayRawRankAction_laws X m)
    ((firstVertexMap (selfEqRankSing X (m + 1))).app (op ⦋n⦌) c)
    (dimension X m c) (colour.comp OrderHom.id.uliftLeftMap)
    a b r.1 r.2.1.le r.2.2 (prefixFamily X m c r.2.1.le)

private abbrev preChart {n : ℕ} (c : RankChain X m n) (a : T.{0} n) :=
  eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum)
    (nativeMayRawRankOrdinary_cotensorIso X h c a.as.down).hom (nativeMayRawRankActionObject X m)

/-- The actual split mixed hom, on the strict ordinary source object,
with the original pure suffix. -/
def nativeMayRawRankMixedSplit {n : ℕ} (c : RankChain X m n) (colour : Fin (n + 1) →o Fin 2)
    (a b : T.{0} n) (r : Gap a.as.down b.as.down) :
    (a ⟶[SSet.{0}] b) ⟶ ((ordinary X h m c).obj a ⟶[SSet.{0}] (pure X m c).obj b) :=
  bareSplit X m c colour a b r ≫ preChart X h m c a

omit [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)] in
/-- The strict prefix on the degenerate one-simplex of a subdivision
vertex is the constant identity label. -/
theorem nativeMayRankStrictPrefix_degenerate (k : ℕ)
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) 0) :
    let p := (SimplexCategory.toCat.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).toFunctor
    nativeMayRankStrictPrefix X k (p ⋙ c) (Fin.zero_le (1 : Fin 2)) =
      ContinuousMap.const _ 1 := by
  intro p
  let d := p ⋙ c
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (Fin.zero_le 1)
  have pull : d.map f = c.map (𝟙 (0 : Fin 1)) := rfl
  have e : d.map f = 𝟙 (c.obj 0) := pull.trans (c.map_id _)
  have arrow : nativeMayRankChainArrow X k d (Fin.zero_le (1 : Fin 2)) = 𝟙 _ :=
    congrArg (fun v : c.obj 0 ⟶ c.obj 0 => v.down.hom.unop) e
  refine ContinuousMap.ext fun u => ?_
  change selfEqRankFamily X k (c.obj 0).objDown.2
    ((nativeMayRankChainArrow X k d (Fin.zero_le (1 : Fin 2))).toOrderHom 0) u = 1
  rw [arrow]
  exact selfEqRankFamily_zero X k (c.obj 0).objDown.2 u

/-- At a vertical edge the charted split is the constant first-vertex
evaluation followed by the chart prewhisker. -/
theorem nativeMayRawRankMixedSplit_vertical (c : RankChain X m 0) :
    let d := (SimplexCategory.toCat.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).toFunctor ⋙ c
    let a : T.{0} 1 := ⟨ULift.up 0⟩
    let b : T.{0} 1 := ⟨ULift.up 1⟩
    let r : Gap a.as.down b.as.down := ⟨1, by decide, le_rfl⟩
    let A := maySingularPower (smallPointed X) (m + 1)
    let v := SimplexCategory.const ⦋0⦌ (c.obj 0).objDown.1.unop 0
    nativeMayRawRankMixedSplit X h m d (OrderHom.id : Fin 2 →o Fin 2) a b r =
      (toUnit _ ≫ eHomEquiv SSet.{0} (C := NativeCofSpectrum)
        (asCofSpectrumMap (cotensorAtVertex v A))) ≫ preChart X h m d a := by
  intro d a b r A v
  let s := (firstVertexMap (selfEqRankSing X (m + 1))).app (op ⦋1⦌) d
  let F := mayCotensorDimensionChain d
  let laws := nativeMayRawRankAction_laws X m
  have label : prefixFamily X m d (Fin.zero_le (1 : Fin 2)) =
      ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) A :=
    (congrArg (maySingularPowerFamily X) (nativeMayRankStrictPrefix_degenerate X (m + 1) c)).trans
      (maySingularPowerFamily_one X (c.obj 0).objDown.1.unop.len (m + 1))
  calc
    _ = nativeMayMixedRankInterval X laws s (dimension X m d)
        ((OrderHom.id : Fin 2 →o Fin 2).comp OrderHom.id.uliftLeftMap)
        a b 1 r.2.1.le le_rfl (ignoreFamilyParameter (SSet.stdSimplex.obj (F.obj (op 0))) A) ≫
          preChart X h m d a :=
      congrArg (fun f => nativeMayMixedRankInterval X laws s (dimension X m d)
        ((OrderHom.id : Fin 2 →o Fin 2).comp OrderHom.id.uliftLeftMap) a b 1 r.2.1.le le_rfl f ≫
        preChart X h m d a) label
    _ = _ := congrArg (· ≫ preChart X h m d a) (nativeMayMixedRankInterval_vertical X laws s F)

end StableAdams.EvenPicardSpectrum.MayRectification
