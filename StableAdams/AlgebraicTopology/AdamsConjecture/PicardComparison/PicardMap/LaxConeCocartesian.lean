module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.RelativeNerve
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianEdge
import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.PresentationMap
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem inverseTriangles {E : SSet.{1}} [E.Quasicategory] (s : E _⦋1⦌)
    (h : IsEquivEdge (SSet.Edge.mk' s)) :
    Nonempty (EdgeInv (SSet.yonedaEquiv.symm s)) := by
  obtain ⟨g, ⟨a⟩, ⟨b⟩⟩ := (isEquivEdge_iff _).1 h
  refine ⟨⟨SSet.yonedaEquiv.symm g.edge, SSet.yonedaEquiv.symm a.simplex,
    SSet.yonedaEquiv.symm b.simplex, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, a.d₂, SSet.Edge.mk'_edge]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, a.d₀]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.σ_comp_yonedaEquiv_symm, a.d₁, SSet.Edge.id_edge]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, b.d₂]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, b.d₀, SSet.Edge.mk'_edge]
  · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      SSet.stdSimplex.σ_comp_yonedaEquiv_symm, b.d₁, SSet.Edge.id_edge]

private theorem cast_WSD (p : ℕ) {n : ℕ} {A B : SObj CofSp n} (h : A = B) :
    WSD (WCW (WJp p)) (eqToHom h) := by
  cases h
  exact (WSD (WCW (WJp p))).id_mem _

variable {B : Type 1} [SmallCategory B] (T : B ⥤ CoCart.FinS.{1}) (p : ℕ)
  (L : LaxCone (T ⋙ pushCat.{0, 1} CofSp))

theorem spectrumOverTagOfLax_isCoCartesian
    (hL : ∀ {b c : B} (f : b ⟶ c), WSD (WCW (WJp p)) (L.φ f))
    (e : (Δ[1] : SSet.{1}) ⟶ nerve B) :
    PrefixSlice.IsCoCartesian (proj (specY (WJp p))) (e ≫ spectrumOverTagOfLax T p L) := by
  let b : ComposableArrows B 1 := SSet.yonedaEquiv e
  let t := relNerveAlongSimp T (NF (pushCat.{0, 1} CofSp)) (laxSimp L b)
  let η := ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)
  have he : e ≫ spectrumOverTagOfLax T p L =
      SSet.yonedaEquiv.symm (mapY η t : (RN (specY (WJp p))) _⦋1⦌) := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_comp _ _).trans (Equiv.apply_symm_apply _
      (mapY η t : (RN (specY (WJp p))) _⦋1⦌)).symm
  rw [he]
  apply isCoCartesian_of_topv_inv
  have htop : topv t = pushTop L b :=
    eq_of_heq ((topv_eq_ev (laxSimp L b)).trans (heq_of_eq (LVFam.ev_toSimp _ _)))
  rw [topv_mapY, htop]
  apply Classical.choice
  apply inverseTriangles
  let top := T.map (toTop b 1)
  let W := WCW (WJp p)
  have hc : WSD W ((Fm (T ⋙ pushCat.{0, 1} CofSp) (toTop b 1)).map (L.φ b.hom)) :=
    push_rel W (WCW_iso _) (WCW_tensor _) top.down.1 top.down.2 _ (hL b.hom)
  have hW : WSD W (pushTop L b).hom := by
    change WSD W (eqToHom _ ≫ (Fm (T ⋙ pushCat.{0, 1} CofSp) (toTop b 1)).map (L.φ b.hom))
    exact (WSD W).comp_mem _ _ (cast_WSD p _) hc
  change IsEquivEdge (SSet.Edge.mk' ((ell (WSD W)).app _ (pushTop L b)))
  rw [← ComposableArrows.mk₁_hom (pushTop L b)]
  exact StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction.ell_marked (WSD W) _ hW

end StableAdams.EvenPicardSpectrum.MayRectification
