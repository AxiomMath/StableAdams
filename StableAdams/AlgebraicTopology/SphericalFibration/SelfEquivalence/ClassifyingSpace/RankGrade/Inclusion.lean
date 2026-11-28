module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.ActionNerve
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.SingularNerveGrade
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum

variable (X : SmashPow.PtSSet.{1})

/-- The trivial action presenting the one-object classifying category of the actual rank-k monoid. -/
def selfEqRankMonoidAction (k : ℕ) : KRightAction PUnit.{2} (SM X k) where
  act x _ := x
  act_one _ := rfl
  act_mul _ _ _ := rfl
  continuous_mul := kcont_mul_seq
  continuous_act := continuous_fst.comp continuous_kspace_val

private abbrev D := selfEqDiscreteFixedSmash X
private abbrev C := (D X).toKPermCat.toKArrowCat

/-- Embed the one-object category by its literal rank tag on objects and arrows. -/
def selfEqRankMonoidInclusion (k : ℕ) :
    KArrowFunctor (selfEqRankMonoidAction X k).actionCat (C X) where
  obMap x := ⟨k, x⟩
  morMap f := ⟨k, f⟩
  continuous_obMap := continuous_sigmaMk (i := k) (σ := fun _ : ℕ => PUnit.{2})
  continuous_morMap := (continuous_sigmaMk (i := k) (σ := fun i => StableAdams.SectionedFibrationClassification.KSpace (PUnit.{2} × SM X i)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

private theorem rankInclusion_grade (k : ℕ) {K : SimplexCategoryᵒᵖ}
    (s : (selfEqRankMonoidAction X k).actionCat.singNerve.obj K) :
    gRank (C := C X) (D X).grade ((selfEqRankMonoidInclusion X k).singNerveMap.app K s) = k :=
  gRank_singNerveMap (C := (selfEqRankMonoidAction X k).actionCat)
    (ρ := fun _ => k) continuous_const (fun _ => rfl)
    (selfEqRankMonoidInclusion X k) (D X).grade (fun _ => k) (fun _ => rfl) s

/-- The map of actual singular nerves lands in the subcomplex cut out by grade k. -/
def selfEqRankMonoidToGrade (k : ℕ) :
    (selfEqRankMonoidAction X k).actionCat.singNerve ⟶ (selfEqUnaryGrade X k).toSSet where
  app K := TypeCat.ofHom fun s => ⟨(selfEqRankMonoidInclusion X k).singNerveMap.app K s,
    rankInclusion_grade X k s⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun s =>
    Subtype.ext (ConcreteCategory.congr_hom ((selfEqRankMonoidInclusion X k).singNerveMap.naturality f) s)

end StableAdams.EvenPicardSpectrum
