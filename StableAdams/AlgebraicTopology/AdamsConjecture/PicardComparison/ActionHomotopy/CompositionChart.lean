module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.CoherentNerve
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.Prefix
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Multiplicativity
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.FrameMappingSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Parameter
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.HomExt
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SectionedFibrationClassification.Binerve

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {K L : SSet.{v}} {A A' B B' E : C}

/-- Move the strict ordinary source charts through the first mixed
enriched composite by the actual chart square on the source arrow. -/
theorem nativeMayMixedComp_sourceChart (chartA : A ⟶ A') (chartB : B ⟶ B')
    (s : K ⟶ sHom A B) (s' : K ⟶ sHom A' B') (t : L ⟶ sHom B' E)
    (square : s ≫ eHomWhiskerLeft SSet.{v} A chartB =
      s' ≫ eHomWhiskerRight SSet.{v} chartA B') :
    (s' ⊗ₘ t) ≫ eComp SSet.{v} A' B' E ≫ eHomWhiskerRight SSet.{v} chartA E =
      (s ⊗ₘ (t ≫ eHomWhiskerRight SSet.{v} chartB E)) ≫ eComp SSet.{v} A B E := by
  rw [eComp_eHomWhiskerRight]
  calc
    _ = ((s' ≫ eHomWhiskerRight SSet.{v} chartA B') ⊗ₘ t) ≫ eComp SSet.{v} A B' E := by
      rw [← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    _ = (s ⊗ₘ t) ≫ eHomWhiskerLeft SSet.{v} A chartB ▷ sHom B' E ≫ eComp SSet.{v} A B' E := by
      rw [← square, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    _ = _ := by
      rw [StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.whiskerLeft_comp_eq, ← Category.assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom, Category.comp_id]

/-- Source-chart precomposition preserves a mixed composite with a
pure target interval. -/
theorem nativeMayMixedComp_targetChart (chart : A ⟶ A')
    (s : K ⟶ sHom A' B) (t : L ⟶ sHom B E) :
    (s ⊗ₘ t) ≫ eComp SSet.{v} A' B E ≫ eHomWhiskerRight SSet.{v} chart E =
      ((s ≫ eHomWhiskerRight SSet.{v} chart B) ⊗ₘ t) ≫ eComp SSet.{v} A B E := by
  rw [eComp_eHomWhiskerRight, ← Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    Category.comp_id]

/-- Restrict a cotensor after acting pointwise or restrict both the
cotensor and its acting family first. -/
theorem cotensorPostAction_restriction {K L : SSet.{0}} {A B : PtSSet.{0}}
    (i : K ⟶ L) (f : smash (plus.obj L) A ⟶ B) :
    cotensorPostAction f ≫ cotensorRestriction i B =
      cotensorRestriction i A ≫ cotensorPostAction (smashMap (plus.map i) (𝟙 _) ≫ f) := by
  apply ptCotensor_hom_ext
  intro U x t
  let tL := ((plus.map i).app U).toFun t
  let xK := ((cotensorRestriction i A).app U).toFun x
  change (((((cotensorPostAction f).app U).toFun x).app U (𝟙 _)).toFun tL) =
    (((((cotensorPostAction (smashMap (plus.map i) (𝟙 _) ≫ f)).app U).toFun xK).app U (𝟙 _)).toFun t)
  rw [cotensorPostAction_apply, cotensorPostAction_apply]
  rfl

attribute [local instance] symSimplicial

private abbrev RankChain (X : PtSSet.{1}) (m n : ℕ) :=
  ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) n

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X)

/-- The strict source label acts before the cotensor is restricted to
the later ordinary simplex. -/
def nativeMayRawRankCotensorActionArrow {m n : ℕ} (c : RankChain X m n)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    nativeMayRankCotensor X (m + 1) (c.obj a).objDown.1.unop.len ⟶
      nativeMayRankCotensor X (m + 1) (c.obj b).objDown.1.unop.len :=
  asCofSpectrumMap (cotensorPostAction (maySingularPowerFamily X (nativeMayRankStrictPrefix X (m + 1) c hab)) ≫
    cotensorRestriction (SSet.stdSimplex.map (nativeMayRankChainArrow X (m + 1) c hab))
      (maySingularPower (smallPointed X) (m + 1)))

set_option maxHeartbeats 1100000 in
private theorem singletonOperator_cotensorAction {m n : ℕ} (c : RankChain X m n)
    {a b : Fin (n + 1)} (hab : a ≤ b) :
    let theta := nativeMayRankChainArrow X (m + 1) c hab
    let label := nativeMayRankStrictPrefix X (m + 1) c hab
    maySingularPowerOperatorOfSimplex X theta [m + 1] label =
      (ρ_ (nativeMayRankCotensor X (m + 1) (c.obj a).objDown.1.unop.len)).hom ≫
        nativeMayRawRankCotensorActionArrow X c hab := by
  intro theta label
  rw [maySingularPowerOperatorOfSimplex_single X theta (m + 1) label,
    ← maySingularPowerFamily_parameter X theta label, ← asCofSpectrumMap_comp,
    ← cotensorPostAction_restriction]
  rfl

set_option maxHeartbeats 1600000 in
/-- The complete pure-source hom commutes with the two actual singleton
charts and the action-before-restriction arrow used in a mixed splice. -/
theorem nativeMayRawRankCoherent_cotensorActionChart {m n : ℕ} (c : RankChain X m n)
    (a b : T.{0} n) (hab : a.as ≤ b.as) :
    let F := (nativeMayRawRankCoherent X h (m + 1)).app (op ⦋n⦌) c
    let chartA := nativeMayRawRankOrdinary_cotensorIso X h c a.as.down
    let chartB := nativeMayRawRankOrdinary_cotensorIso X h c b.as.down
    let t := nativeMayRawRankCotensorActionArrow X c (show a.as.down ≤ b.as.down from hab)
    F.map a b ≫ eHomWhiskerLeft SSet.{0} (F.obj a) chartB.hom =
      (toUnit _ ≫ eHomEquiv SSet.{0} (C := NativeCofSpectrum) t) ≫
        eHomWhiskerRight SSet.{0} chartA.hom _ := by
  intro F chartA chartB t
  have R := nativeMayRawRankCoherent_hom_target X h c a b hab
  have S := singletonOperator_cotensorAction X c (show a.as.down ≤ b.as.down from hab)
  let eqA := nativeMayRawRankOrdinary_obj X h c a.as.down
  have hom : chartA.hom ≫ t =
      eqToHom eqA ≫ maySingularPowerOperatorOfSimplex X
        (nativeMayRankChainArrow X (m + 1) c (show a.as.down ≤ b.as.down from hab))
        [m + 1] (nativeMayRankStrictPrefix X (m + 1) c (show a.as.down ≤ b.as.down from hab)) :=
    (Category.assoc _ _ _).trans (congrArg (eqToHom eqA ≫ ·) S.symm)
  exact R.trans ((congrArg (toUnit _ ≫ ·) ((congrArg (eHomEquiv SSet.{0}) hom.symm).trans
    (MappingComplexComponents.eHomEquiv_comp_whiskerRight chartA.hom t).symm)).trans (Category.assoc _ _ _).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
