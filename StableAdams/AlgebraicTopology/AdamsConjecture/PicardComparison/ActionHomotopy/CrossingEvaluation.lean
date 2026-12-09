module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.CotensorCrossing.PathEvaluation
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.UniverseLowering
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.ColoredTuple
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.SourceOperator
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.CotensorChartRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1}) (m : ℕ)
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev RankBar := selfEqRankSing X (m + 1)
private abbrev RankChain (n : ℕ) := ComposableArrows (simplexCategoryOf (RankBar X m)) n
private abbrev RankLaws := NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m)
private abbrev power := maySingularPower (smallPointed X) (m + 1)
private abbrev raw := nativeMayRawRankActionObject X m

/-- The exact small-enrichment label chain at the first-vertex simplex
of an actual subdivided rank simplex. -/
abbrev nativeMaySubdividedSmallLabelChain {n : ℕ} (laws : RankLaws X m) (c : RankChain X m n) :
    ComposableArrows (Lvl NativeCofSpectrum n) n :=
  ((firstVertexMap (RankBar X m) ≫ nativeMayRawRankActionDiagonal laws).app (op ⦋n⦌) c) ⋙
    nativeMayLowerLevel NativeCofSpectrum n

/-- The pure endpoint is the coherent simplex of this same lowered label chain. -/
theorem nativeMaySubdividedSmallLabelChain_eta {n : ℕ} (laws : RankLaws X m)
    (c : RankChain X m n) :
    (firstVertexMap (RankBar X m) ≫ nativeMayRawRankAction m laws).app (op ⦋n⦌) c =
      FreeChain.eta.app (op ⦋n⦌) (nativeMaySubdividedSmallLabelChain X m laws c) :=
  nativeMayLowerEta NativeCofSpectrum
    ((firstVertexMap (RankBar X m) ≫ nativeMayRawRankActionDiagonal laws).app (op ⦋n⦌) c)

private theorem lower_pull (C : Type 1) [Category.{0} C] [SimplicialCategory C]
    {n r : ℕ} (θ : ⦋r⦌ ⟶ ⦋n⦌) (L : ComposableArrows (Lvl (ULiftEnr C) n) n) :
    FreeChain.pullChain θ L ⋙ nativeMayLowerLevel C r =
      FreeChain.pullChain θ (L ⋙ nativeMayLowerLevel C n) := by
  exact Functor.hext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

private theorem lower_app_restrict (C : Type 1) [Category.{0} C] [SimplicialCategory C]
    {K : SSet.{1}} (F : K ⟶ D (ULiftEnr C)) {n r : ℕ} (θ : ⦋r⦌ ⟶ ⦋n⦌)
    (s : K _⦋n⦌) :
    F.app (op ⦋r⦌) (K.map θ.op s) ⋙ nativeMayLowerLevel C r =
      FreeChain.pullChain θ (F.app (op ⦋n⦌) s ⋙ nativeMayLowerLevel C n) :=
  (congrArg (· ⋙ nativeMayLowerLevel C r) (NatTrans.naturality_apply F θ.op s)).trans
    (lower_pull C θ (F.app (op ⦋n⦌) s))

theorem nativeMaySubdividedSmallLabelChain_restrict {n r : ℕ} (laws : RankLaws X m)
    (c : RankChain X m n) (θ : ⦋r⦌ ⟶ ⦋n⦌) :
    nativeMaySubdividedSmallLabelChain X m laws ((nerve (simplexCategoryOf (RankBar X m))).map θ.op c) =
      FreeChain.pullChain θ (nativeMaySubdividedSmallLabelChain X m laws c) :=
  lower_app_restrict NativeCofSpectrum
    (firstVertexMap (RankBar X m) ≫ nativeMayRawRankActionDiagonal laws) θ c

private abbrev dimension {n : ℕ} (c : RankChain X m n) :
    (ULift.{0} (Fin (n + 1)))ᵒᵖ ⥤ SimplexCategory :=
  (OrderHom.id.uliftLeftMap : ULift.{0} (Fin (n+1)) →o Fin (n+1)).monotone.functor.op ⋙
    mayCotensorDimensionChain c

private abbrev PathS {n : ℕ} (a b : T.{0} n) := (a ⟶[SSet.{0}] b)

private abbrev bareSource {n : ℕ} (c : RankChain X m n) (a : T.{0} n) : NativeCofSpectrum :=
  nativeMayRankCotensor X (m + 1) (c.obj a.as.down).objDown.1.unop.len

/-- Evaluate the genuine native cotensor at the source vertex selected
by the mixed path. -/
def nativeMayMixedRankBareEvaluation {n : ℕ} (c : RankChain X m n)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} n) :
    PathS a b ⟶ (bareSource X m c a ⟶[SSet.{0}] raw X m) :=
  mayCotensorPathEvaluation (dimension X m c) (colour.comp OrderHom.id.uliftLeftMap)
    (power X m) a.as b.as

theorem nativeMayMixedRankBareEvaluation_restrict {n r : ℕ} (c : RankChain X m n)
    (α : ⦋r⦌ ⟶ ⦋n⦌) (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} r)
    (hab : a.as ≤ b.as) (hb : colour (α.toOrderHom b.as.down) ≠ 0) :
    let F := SimplicialThickening.functor α.toOrderHom.uliftMap
    F.map a b ≫ nativeMayMixedRankBareEvaluation X m c colour (F.obj a) (F.obj b) =
      nativeMayMixedRankBareEvaluation X m ((SimplexCategory.toCat.map α).toFunctor ⋙ c)
        (colour.comp α.toOrderHom) a b :=
  mayCotensorPathEvaluation_thickening (dimension X m c) (colour.comp OrderHom.id.uliftLeftMap)
    (power X m) α.toOrderHom.uliftMap hab hb

/-- All labels following the cotensor evaluation, as the whole mixed
gap product on the actual lowered first-vertex chain. -/
def nativeMayMixedRankGapLabels {n : ℕ} (laws : RankLaws X m) (c : RankChain X m n)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} n) :
    PathS a b ⟶ (raw X m ⟶[SSet.{0}] raw X m) :=
  mayCotensorMixedThetaMap colour a b ≫ (FreeChain.phi (nativeMaySubdividedSmallLabelChain X m laws c)).map a.as b.as

private theorem mixed_labels_restrict {O : Type*} [EnrichedCategory SSet.{0} O]
    {n r : ℕ} (C : ComposableArrows (Lvl O n) n) (C' : ComposableArrows (Lvl O r) r)
    (α : ⦋r⦌ ⟶ ⦋n⦌) (h : C' = FreeChain.pullChain α C)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} r) :
    let F := SimplicialThickening.functor α.toOrderHom.uliftMap
    HEq (F.map a b ≫ mayCotensorMixedThetaMap colour (F.obj a) (F.obj b) ≫
      (FreeChain.phi C).map (F.obj a).as (F.obj b).as)
      (mayCotensorMixedThetaMap (colour.comp α.toOrderHom) a b ≫ (FreeChain.phi C').map a.as b.as) := by
  subst C'
  exact heq_of_eq (mayCotensorMixedThetaMap_phi_natural α C colour a b).symm

theorem nativeMayMixedRankGapLabels_restrict {n r : ℕ} (laws : RankLaws X m) (c : RankChain X m n)
    (α : ⦋r⦌ ⟶ ⦋n⦌) (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} r) :
    let F := SimplicialThickening.functor α.toOrderHom.uliftMap
    F.map a b ≫ nativeMayMixedRankGapLabels X m laws c colour (F.obj a) (F.obj b) =
      nativeMayMixedRankGapLabels X m laws ((SimplexCategory.toCat.map α).toFunctor ⋙ c)
        (colour.comp α.toOrderHom) a b :=
  eq_of_heq (mixed_labels_restrict _ _ α (nativeMaySubdividedSmallLabelChain_restrict X m laws c α)
    colour a b)

private theorem paired_restrict {S S' A B C : SSet.{0}}
    (f : S' ⟶ S) {l : S ⟶ A} {r : S ⟶ B}
    {l' : S' ⟶ A} {r' : S' ⟶ B}
    (hl : f ≫ l = l') (hr : f ≫ r = r') (g : A ⊗ B ⟶ C) :
    f ≫ lift l r ≫ g = lift l' r' ≫ g := by
  rw [← Category.assoc, comp_lift, hl, hr]

/-- Evaluate the actual free cotensor and apply the original mixed gap labels. -/
def nativeMayMixedRankBareGapHom {n : ℕ} (laws : RankLaws X m)
    (c : RankChain X m n) (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} n) :
    PathS a b ⟶ (bareSource X m c a ⟶[SSet.{0}] raw X m) :=
  lift (nativeMayMixedRankBareEvaluation X m c colour a b)
      (nativeMayMixedRankGapLabels X m laws c colour a b) ≫
    eComp SSet.{0} _ (raw X m) (raw X m)

theorem nativeMayMixedRankBareGapHom_restrict {n r : ℕ} (laws : RankLaws X m)
    (c : RankChain X m n) (α : ⦋r⦌ ⟶ ⦋n⦌) (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} r)
    (hab : a.as ≤ b.as) (hb : colour (α.toOrderHom b.as.down) ≠ 0) :
    let F := SimplicialThickening.functor α.toOrderHom.uliftMap
    F.map a b ≫ nativeMayMixedRankBareGapHom X m laws c colour (F.obj a) (F.obj b) =
      nativeMayMixedRankBareGapHom X m laws ((SimplexCategory.toCat.map α).toFunctor ⋙ c)
        (colour.comp α.toOrderHom) a b :=
  paired_restrict _ (nativeMayMixedRankBareEvaluation_restrict X m c α colour a b hab hb)
    (nativeMayMixedRankGapLabels_restrict X m laws c α colour a b) _

/-- The raw mixed hom on the strict ordinary source chart. -/
def nativeMayMixedRankGapHom {n : ℕ} (h : MayOperatorBarGrothLaws X) (laws : RankLaws X m)
    (c : RankChain X m n) (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} n) :
    PathS a b ⟶
      (((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c).obj a.as.down ⟶[SSet.{0}] raw X m) :=
  nativeMayMixedRankBareGapHom X m laws c colour a b ≫
    eHomWhiskerRight SSet.{0} (nativeMayRawRankOrdinary_cotensorIso X h c a.as.down).hom (raw X m)

/-- Outer restriction of the actual mixed hom, including the strict
ordinary source chart and operators omitting the first target vertex. -/
theorem nativeMayMixedRankGapHom_restrict {n r : ℕ} (h : MayOperatorBarGrothLaws X)
    (laws : RankLaws X m) (c : RankChain X m n) (α : ⦋r⦌ ⟶ ⦋n⦌)
    (colour : Fin (n + 1) →o Fin 2) (a b : T.{0} r)
    (ha : colour (α.toOrderHom a.as.down) = 0) (hb : colour (α.toOrderHom b.as.down) ≠ 0) :
    let F := SimplicialThickening.functor α.toOrderHom.uliftMap
    HEq (nativeMayMixedRankGapHom X m h laws ((SimplexCategory.toCat.map α).toFunctor ⋙ c)
        (colour.comp α.toOrderHom) a b)
      (F.map a b ≫ nativeMayMixedRankGapHom X m h laws c colour (F.obj a) (F.obj b)) := by
  let F := SimplicialThickening.functor α.toOrderHom.uliftMap
  have hab : a.as ≤ b.as := by
    by_contra hn
    have hn' : b.as.down ≤ a.as.down := (le_of_lt (lt_of_not_ge hn) : b.as ≤ a.as)
    apply hb
    exact le_antisymm (ha ▸ colour.monotone (α.toOrderHom.monotone hn')) (Fin.zero_le _)
  exact nativeMayRawRankOrdinary_cotensorChart_comp_reindex X h α c a.as.down
    (F.map a b) (raw X m)
    (nativeMayMixedRankBareGapHom X m laws c colour (F.obj a) (F.obj b))
    (nativeMayMixedRankBareGapHom X m laws ((SimplexCategory.toCat.map α).toFunctor ⋙ c)
      (colour.comp α.toOrderHom) a b)
    (nativeMayMixedRankBareGapHom_restrict X m laws c α colour a b hab hb).symm

end StableAdams.EvenPicardSpectrum.MayRectification
