module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitSquare
public import StableAdams.AlgebraicTopology.Quasicategory.Core.PrismVerticalEdge
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RelativeHomotopy
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.LiftHomotopy
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.BifibrantComparisonStrings StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun
open StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.SymStab (WJp)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] symSimplicial

private abbrev centralLL (p : ℕ) := LocalizedFunctorJHomotopy.LL.{0, 1} (WJp p)
private abbrev post (p : ℕ) := DiscreteHc.hcMap (nativeCentralReflected p) ≫ nativeCentralPsi p
private abbrev raw (p : ℕ) := nativeCentralRawNerve p

local instance markedRawPrismQuasicategory (p : ℕ) :
    (centralLL p).Quasicategory := LocalizationSourceMap.llQuasicategory (WJp p)

private theorem liftedEdge_equiv (p : ℕ)
    (s t : (hcNerve.{0, 1} (NativeCentralUnitSquares p)) _⦋1⦌)
    (h : (raw p).app (op ⦋1⦌) s = (raw p).app (op ⦋1⦌) t)
    (he : IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) s))) :
    IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) t)) := by
  let a := SSet.yonedaEquiv.symm s
  let b := SSet.yonedaEquiv.symm t
  have hs : a ≫ raw p = b ≫ raw p := by
    apply SSet.yonedaEquiv.injective
    simpa only [SSet.yonedaEquiv_comp, a, b, Equiv.apply_symm_apply] using h
  obtain ⟨H⟩ := nativeCentralAction_lifts_jHomotopy p a b hs
  obtain ⟨e, hequiv⟩ := CTest.eqRel_of_jHomotopy H
  let w : (Δ[1] : SSet.{1}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let W : Set ((Δ[1] : SSet.{1}) _⦋1⦌) := {w}
  have hm := replete (Δ[1] : SSet.{1}) W (centralLL p) e.edge
    ((isEquivEdge_congr e (SSet.Edge.mk' e.edge) rfl).1 hequiv)
  rw [e.src_eq, e.tgt_eq] at hm
  have ha : a.app (op ⦋1⦌) w = s := by
    exact (SSet.yonedaEquiv_symm_app_id s).trans rfl
  have hb : b.app (op ⦋1⦌) w = t := by
    exact (SSet.yonedaEquiv_symm_app_id t).trans rfl
  have h₀ : IsMarked (Δ[1] : SSet.{1}) W (centralLL p) (CTest.toV (a ≫ post p)) := by
    intro z hz
    have hz' : z = w := hz
    subst z
    change IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) (a.app (op ⦋1⦌) w)))
    rwa [ha]
  have h₁ := hm.mp h₀ w (Set.mem_singleton _)
  change IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) (b.app (op ⦋1⦌) w))) at h₁
  rwa [hb] at h₁

/-- A raw marked prism lifts with both endpoint maps prescribed. Its
marked edge localizes to an equivalence if the same raw edge has one
square lift with that property. -/
theorem nativeCentralLocalizedPrism_of_markedRawEdge (p : ℕ) {K : SSet.{1}}
    (a b : K ⟶ hcNerve.{0, 1} (NativeCentralUnitSquares p))
    (P : K ⊗ Δ[1] ⟶ hcNerve.{0, 1} NativeCofSpectrum)
    (h₀ : ι₀ ≫ P = a ≫ raw p) (h₁ : ι₁ ≫ P = b ≫ raw p)
    (x : K _⦋0⦌) (e : (hcNerve.{0, 1} (NativeCentralUnitSquares p)) _⦋1⦌)
    (he : (raw p).app (op ⦋1⦌) e = prismVerticalEdge P x)
    (hequiv : IsEquivEdge (SSet.Edge.mk' ((post p).app (op ⦋1⦌) e))) :
    ∃ H : K ⊗ Δ[1] ⟶ centralLL p,
      ι₀ ≫ H = a ≫ post p ∧ ι₁ ≫ H = b ≫ post p ∧
      IsEquivEdge (SSet.Edge.mk' (prismVerticalEdge H x)) := by
  obtain ⟨L, l₀, l₁, hl, -⟩ := PathObjectSimplicialCategory.lift_htpy_rel (⊥ : K.Subcomplex) a b
    (fun _ _ h => h.elim) (raw p) (nativeCentralRawNerve_rlp p) P h₀ h₁
    (fun _ _ _ h => h.elim)
  have hL : (raw p).app (op ⦋1⦌) (prismVerticalEdge L x) = prismVerticalEdge P x :=
    congrArg (fun G => prismVerticalEdge G x) hl
  exact ⟨L ≫ post p, by rw [← Category.assoc, l₀], by rw [← Category.assoc, l₁],
    liftedEdge_equiv p e (prismVerticalEdge L x) (he.trans hL.symm) hequiv⟩

end StableAdams.EvenPicardSpectrum.MayRectification
