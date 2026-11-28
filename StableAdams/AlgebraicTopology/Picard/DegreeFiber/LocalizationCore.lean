module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.CoreInclusion
public import StableAdams.AlgebraicTopology.Picard.Core.LocalizationComparison
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopVertexChange
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.LeftLoopHomotopyGroup
import StableAdams.AlgebraicTopology.Picard.Core.EndomorphismSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.PicardFundamentalGroup
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.PLocalStableAdamsConjecture.CoreLMap StableAdams.PLocalStableAdamsConjecture.PicardSHom

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
universe u
private theorem reanchor {K L : SSet.{u}} [KanComplex K] [KanComplex L]
    (g : K ⟶ L) (x : K _⦋0⦌) {y : L _⦋0⦌} (h : g.app _ x = y) (n : ℕ) :
    Function.Bijective (mapπ (n := n) g h) ↔ Function.Bijective (mapπ (n := n) g (x := x) rfl) := by
  subst y
  rfl

private abbrev Kp (p : ℕ) := K (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres p) (StableAdams.AlgebraicPermutativeCategories.PicardCore.pres_monoidal p)
private abbrev V (p : ℕ) := LocalizedFunctorJHomotopy.LL (StableAdams.ConnectiveComplexKTheory.SymStab.WJp p)

def picardToLocalizationCore (p : ℕ) : Kp p ⟶ (core (V p) : SSet.{1}) :=
  kanToCore (toLL p)

theorem picardToLocalizationCore_ι (p : ℕ) : picardToLocalizationCore p ≫ (core (V p)).ι = toLL p := rfl

attribute [local instance] Core.LMap_kanComplex

theorem picardToLocalizationCore_mapπ_bijective (p : ℕ) (x : (Kp p) _⦋0⦌) (n : ℕ) :
    Function.Bijective (mapπ (n := n+2) (picardToLocalizationCore p) (x := x) rfl) := by
  let f := picardToLocalizationCore p
  let y := f.app _ x
  let l := Higher.lmapMap x f
  let c := StableAdams.PLocalStableAdamsConjecture.LMapVertex.cmp y
  let t := ofPt x RelativeMorphism.const
  have htotal := (reanchor (NLMap.lmapMap (toLL p) x x) t (lmapMap_idLoop _ x) (n+1)).mpr
    (picard_LL_bijective p x n)
  have hcomp : Function.Bijective (mapπ (n := n+1) c (StableAdams.PLocalStableAdamsConjecture.LMapVertex.cmp_idLoop y) ∘
      mapπ l (Higher.lmapMap_e x f)) := by
    have he : mapπ (n := n+1) c (StableAdams.PLocalStableAdamsConjecture.LMapVertex.cmp_idLoop y) ∘ mapπ l (Higher.lmapMap_e x f) =
        mapπ (NLMap.lmapMap (toLL p) x x) (lmapMap_idLoop _ x) := by
      funext a
      obtain ⟨v,rfl⟩ := π.mk_surjective a
      rfl
    exact he ▸ htotal
  have hl := ((StableAdams.PLocalStableAdamsConjecture.LMapVertex.coreMulEquiv y n).bijective.of_comp_iff' _).mp hcomp
  let a := Higher.lmapHigherPiMulEquiv x n
  let b := Higher.lmapHigherPiMulEquiv y n
  have hh : (b : _ → _) ∘ mapπ l (Higher.lmapMap_e x f) = mapπ (n := n+2) f (x := x) rfl ∘ a :=
    funext (Higher.lmapHigherPiMulEquiv_natural x n f)
  exact (Function.Bijective.of_comp_iff _ a.bijective).mp (hh ▸ b.bijective.comp hl)

open StableAdams.McDuffSegalGroupCompletion StableAdams.PLocalStableAdamsConjecture.DegreeFiberStable.PicardCoreInclusion

def degreeFiberToLocalizationCore (p : ℕ) [Fact p.Prime] (d : ℤ) :
    originalPicardCoreDegreeFiber p d ⟶ (core (V p) : SSet.{1}) :=
  originalPicardCoreDegreeFiberInclusion p d ≫ picardToLocalizationCore p

theorem degreeFiberToLocalizationCore_mapπ_bijective (p : ℕ) [Fact p.Prime] (d : ℤ)
    (x : (originalPicardCoreDegreeFiber p d) _⦋0⦌) (n : ℕ) :
    Function.Bijective (mapπ (n := n+2) (degreeFiberToLocalizationCore p d) (x := x) rfl) := by
  let i := originalPicardCoreDegreeFiberInclusion p d
  let f := picardToLocalizationCore p
  have h := (picardToLocalizationCore_mapπ_bijective p (i.app _ x) n).comp
    (degreeFiber_mapπ_bijective p d x (n+1))
  exact (congrArg Function.Bijective (funext (mapπ_comp (n := n+2) (x := x) i f rfl rfl))).mp h

end StableAdams.EvenPicardSpectrum.MayRectification
