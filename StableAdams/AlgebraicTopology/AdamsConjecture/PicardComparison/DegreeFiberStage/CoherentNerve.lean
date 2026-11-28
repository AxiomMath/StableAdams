module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X)

/-- The coherent pure source of the mixed May prism. -/
def nativeMayRawRankCoherent (k : ℕ) :
    nerve (simplexCategoryOf (selfEqRankSing X k)) ⟶ hcNerve.{0, 1} NativeCofSpectrum :=
  nativeMayRawRankOrdinary X h k ≫ MappingComplexComponents.nerveToCoherent NativeCofSpectrum

private theorem chain_hom_target {C : Type 1} [Category.{0} C] [SimplicialCategory C]
    {n : ℕ} (d : ComposableArrows C n) (a b : T.{0} n) (hab : a.as ≤ b.as)
    {Y : C} (r : d.obj b.as.down ⟶ Y) (g : d.obj a.as.down ⟶ Y)
    (e : d.map (homOfLE (show a.as.down ≤ b.as.down from hab)) ≫ r = g) :
    (MappingComplexComponents.chainFunctor (MappingComplexComponents.uliftChain d)).map a b ≫
      eHomWhiskerLeft SSet.{0} (d.obj a.as.down) r = toUnit _ ≫ eHomEquiv SSet.{0} g := by
  let f := d.map (homOfLE (show a.as.down ≤ b.as.down from hab))
  let post := eHomWhiskerLeft SSet.{0} (d.obj a.as.down) r
  have hc : (MappingComplexComponents.chainFunctor (MappingComplexComponents.uliftChain d)).map a b =
      toUnit _ ≫ eHomEquiv SSet.{0} f := MappingComplexComponents.chainFunctor_map _ hab
  exact (congrArg (· ≫ post) hc).trans ((Category.assoc _ _ _).trans
    (congrArg (toUnit _ ≫ ·)
      ((MappingComplexComponents.eHomEquiv_comp_whiskerLeft f r).trans (congrArg (eHomEquiv SSet.{0}) e))))

/-- The complete pure-source hom on a thickening interval is constant at
the actual labelled ordinary arrow after the target cotensor chart. -/
theorem nativeMayRawRankCoherent_hom_target {m n : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n)
    (a b : T.{0} n) (hab : a.as ≤ b.as) :
    let F := (nativeMayRawRankCoherent X h (m + 1)).app (op ⦋n⦌) c
    let θ := (c.map (homOfLE (show a.as.down ≤ b.as.down from hab))).down.hom.unop
    let g := selfEqRankFamily X (m + 1) (c.obj a.as.down).objDown.2 (θ.toOrderHom 0)
    F.map a b ≫ eHomWhiskerLeft SSet.{0} (F.obj a)
      (nativeMayRawRankOrdinary_cotensorIso X h c b.as.down).hom =
    toUnit _ ≫ eHomEquiv SSet.{0}
      (eqToHom (nativeMayRawRankOrdinary_obj X h c a.as.down) ≫
        maySingularPowerOperatorOfSimplex X θ [m + 1] g) := by
  let f := homOfLE (show a.as.down ≤ b.as.down from hab)
  exact chain_hom_target (C := NativeCofSpectrum)
    ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋n⦌) c) a b hab _ _
    (nativeMayRawRankOrdinary_cotensorSquare X h c f)

end StableAdams.EvenPicardSpectrum.MayRectification
