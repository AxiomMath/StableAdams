module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Parameter

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
open private nativeSpectrumFamily_zero from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
open private nativeFamilyAtVertex_read from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.VertexEvaluation
attribute [local instance] symSimplicial
variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev A (m : ℕ) := PtTop.sing (commonRealPointed X m)

/-- The spectrum mapping simplex of a family of geometric self-equivalences. -/
def nativePositiveEnrichedLabel {m q : ℕ} (g : C(simplexParameter q, SM X (m+1))) :
    (Δ[q] : SSet.{0}) ⟶ sHom ((Lfree 0).obj (A X m)) ((Lfree 0).obj (A X m)) :=
  nativeSpectrumFamily (maySingularPowerFamily X g)

private theorem restriction_transport {G H : PtSSet.{0} ⥤ SymmetricSpectrum} {B C : PtSSet.{0}}
    {K K' : SSet.{0}} (j : K ⟶ K') (n : K' ⟶ sHom (G.obj B) (G.obj C))
    (n' n'' : K ⟶ sHom (G.obj B) (G.obj C)) (h1 : j ≫ n = n') (h2 : n' = n'') (hGH : G = H) :
    j ≫ Eq.rec (motive := fun F _ => K' ⟶ sHom (F.obj B) (F.obj C)) n hGH =
      Eq.rec (motive := fun F _ => K ⟶ sHom (F.obj B) (F.obj C)) n'' hGH := by
  subst hGH h2
  exact h1

theorem nativePositiveEnrichedLabel_restriction {m q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌)
    (g : C(simplexParameter q, SM X (m+1))) :
    SSet.stdSimplex.map θ ≫ nativePositiveEnrichedLabel X g =
      nativePositiveEnrichedLabel X (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩) :=
  restriction_transport (H := Lfree 0) _ _ _ _
    (nativeSpectrumFamily_parameter (A := A X m) (B := A X m) (SSet.stdSimplex.map θ)
      (maySingularPowerFamily X g))
    (congrArg (nativeSpectrumFamily (A := A X m) (B := A X m)) (maySingularPowerFamily_parameter X θ g)) rfl

private theorem vertex_transport {G H : PtSSet.{0} ⥤ SymmetricSpectrum} {B B' : PtSSet.{0}} {q : ℕ}
    (z : _ ⟶ (Δ[0] : SSet.{0})) (j : (Δ[0] : SSet.{0}) ⟶ Δ[q])
    (n : (Δ[q] : SSet.{0}) ⟶ sHom (G.obj B) (G.obj B))
    (n' : (Δ[0] : SSet.{0}) ⟶ sHom (G.obj B) (G.obj B)) (k₀ : B ⟶ B) (k : B' ⟶ B')
    (h1 : j ≫ n = n') (h2 : z ≫ n' = eHomEquiv SSet.{0} (G.map k₀)) (hGH : G = H) (hB : B' = B)
    (h3 : k₀ = Eq.rec (motive := fun T _ => T ⟶ T) k hB) :
    (z ≫ j) ≫ Eq.rec (motive := fun F _ => (Δ[q] : SSet.{0}) ⟶ sHom (F.obj B) (F.obj B)) n hGH =
      Eq.rec (motive := fun T _ => _ ⟶ sHom (H.obj T) (H.obj T)) (eHomEquiv SSet.{0} (H.map k)) hB := by
  subst hGH hB h3
  exact (Category.assoc _ _ _).trans ((congrArg (z ≫ ·) h1).trans h2)

theorem nativePositiveEnrichedLabel_vertex {m q : ℕ} (v : ⦋0⦌ ⟶ ⦋q⦌)
    (g : C(simplexParameter q, SM X (m+1))) :
    (SSet.stdSimplex.isTerminalObj₀.from _ ≫ SSet.stdSimplex.map v) ≫ nativePositiveEnrichedLabel X g =
      eHomEquiv SSet.{0} ((Lfree 0).map (PtTop.singMap (nativeConstantLabelAtPoint X (g (stdSimplex.map v.toOrderHom default))))) := by
  refine vertex_transport (H := Lfree 0) _ _ _ _ _
    (PtTop.singMap (nativeConstantLabelAtPoint X (g (stdSimplex.map v.toOrderHom default))))
    (nativeSpectrumFamily_parameter (A := A X m) (B := A X m) (SSet.stdSimplex.map v) (maySingularPowerFamily X g))
    (nativeSpectrumFamily_zero _) rfl rfl ?_
  apply NatTrans.ext
  funext U
  apply Pointed.Hom.ext
  funext x
  exact nativeFamilyAtVertex_read v g U x

private def assembleSingMap (T : TopCat.{1}) (K : SSet.{0})
    (F : ∀ {q : ℕ}, C(simplexParameter q, T) → ((Δ[q] : SSet.{0}) ⟶ K))
    (res : ∀ {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (g : C(simplexParameter q, T)),
      SSet.stdSimplex.map θ ≫ F g = F (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩)) :
    TopCat.toSSet.obj T ⟶ SSet.uliftFunctor.{1,0}.obj K where
  app U := ↾fun x => ULift.up (SSet.yonedaEquiv (F (T.toSSetObjEquivSet U x)))
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    let g := T.toSSetObjEquivSet U x
    have h : T.toSSetObjEquivSet V ((TopCat.toSSet.obj T).map θ x) =
        g.comp ⟨_, stdSimplex.continuous_map θ.unop.toOrderHom⟩ :=
      ContinuousMap.ext fun z => TopCat.toSSetObjEquivSet_naturality_apply θ.unop x z
    apply congrArg ULift.up
    exact (congrArg (fun k => SSet.yonedaEquiv (F k)) h).trans
      ((congrArg SSet.yonedaEquiv (res θ.unop g).symm).trans
        (SSet.yonedaEquiv_naturality θ.unop (F g)).symm)

/-- The unreplaced enriched suspension map on the entire singular complex of labels. -/
def nativePositiveEnrichedSingMap (m : ℕ) :
    TopCat.toSSet.obj (TopCat.of (SM X (m+1))) ⟶
      SSet.uliftFunctor.{1,0}.obj (sHom ((Lfree 0).obj (A X m)) ((Lfree 0).obj (A X m))) :=
  assembleSingMap _ _ (nativePositiveEnrichedLabel X) (nativePositiveEnrichedLabel_restriction X)

end StableAdams.EvenPicardSpectrum.MayRectification
