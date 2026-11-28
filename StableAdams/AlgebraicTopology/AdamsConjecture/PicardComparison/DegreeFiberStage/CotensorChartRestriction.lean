module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.SpectrumNerve
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal StableAdams.SmashingLocalization.symSimplicial CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

private theorem singletonCharts {A A' B : CofSp}
    (e : A = B ⊗ 𝟙_ CofSp) (e' : A' = B ⊗ 𝟙_ CofSp) :
    let l := eqToIso e ≪≫ ρ_ B
    let r := eqToIso e' ≪≫ ρ_ B
    HEq l r ∧ HEq l.hom r.hom ∧ HEq l.inv r.inv ∧
      ∀ (Z : NativeCofSpectrum),
        HEq (eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) l.hom Z)
          (eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) r.hom Z) := by
  subst A A'
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl, fun _ => HEq.rfl⟩

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]
  (h : MayOperatorBarGrothLaws X)

/-- An outer simplex operator selects the same strict singleton chart,
with its actual source object, inverse and enriched precomposition. -/
theorem nativeMayRawRankOrdinary_cotensorIso_reindex {m q r : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) q)
    (a : Fin (r + 1)) :
    let c' := (SimplexCategory.toCat.map θ).toFunctor ⋙ c
    let b := θ.toOrderHom a
    let l := nativeMayRawRankOrdinary_cotensorIso X h c' a
    let r := nativeMayRawRankOrdinary_cotensorIso X h c b
    HEq l r ∧ HEq l.hom r.hom ∧ HEq l.inv r.inv ∧
      ∀ (Z : NativeCofSpectrum),
        HEq (eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) l.hom Z)
          (eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) r.hom Z) :=
  singletonCharts (nativeMayRawRankOrdinary_obj X h ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) a)
    (nativeMayRawRankOrdinary_obj X h c (θ.toOrderHom a))

private theorem comp_chart_heq {K L T A B : SSet.{0}}
    (j : K ⟶ L) (f : L ⟶ T) {l : T ⟶ A} {r : T ⟶ B}
    (obj_eq : A = B) (map_eq : HEq l r) :
    HEq ((j ≫ f) ≫ l) (j ≫ f ≫ r) := by
  subst B
  exact heq_of_eq ((Category.assoc j f l).trans (congrArg (fun k => j ≫ f ≫ k) (eq_of_heq map_eq)))

/-- Reindexing a family on the free cotensor reindexes its actual mixed
hom after precomposition by the strict chart. -/
theorem nativeMayRawRankOrdinary_cotensorChart_comp_reindex {m q r : ℕ}
    (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X (m + 1))) q)
    (a : Fin (r + 1)) {K L : SSet.{0}} (j : K ⟶ L) (Z : NativeCofSpectrum) :
    let T : NativeCofSpectrum :=
      nativeMayRankCotensor X (m + 1) (c.obj (θ.toOrderHom a)).objDown.1.unop.len
    ∀ (f : L ⟶ sHom T Z) (g : K ⟶ sHom T Z), g = j ≫ f →
      let chartLeft := nativeMayRawRankOrdinary_cotensorIso X h ((SimplexCategory.toCat.map θ).toFunctor ⋙ c) a
      let chartRight := nativeMayRawRankOrdinary_cotensorIso X h c (θ.toOrderHom a)
      HEq (g ≫ eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) chartLeft.hom Z)
        (j ≫ f ≫ eHomWhiskerRight SSet.{0} (C := NativeCofSpectrum) chartRight.hom Z) := by
  intro T f g hg chartLeft chartRight
  subst g
  let c' := (SimplexCategory.toCat.map θ).toFunctor ⋙ c
  let b := θ.toOrderHom a
  have obj_eq : ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋r⦌) c').obj a =
      ((nativeMayRawRankOrdinary X h (m + 1)).app (op ⦋q⦌) c).obj b :=
    (nativeMayRawRankOrdinary_obj X h c' a).trans
      (nativeMayRawRankOrdinary_obj X h c b).symm
  exact comp_chart_heq j f (congrArg (fun V : NativeCofSpectrum => sHom V Z) obj_eq)
    ((nativeMayRawRankOrdinary_cotensorIso_reindex X h θ c a).2.2.2 Z)

end StableAdams.EvenPicardSpectrum.MayRectification
