module

public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.HomotopyComp
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.StableClass
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.GammaCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.Picard.UnitComponent.StableLoopCoordinate
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.LoopHomotopyInvariance
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.UnitTransport
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.Conjugation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fold-to-unit-loop bridge: the trace in the Picard zero space

Kitchloo, Theorem 5.11 and its proof.

`xiIso p` is the isomorphism between the invertible core `K (Pp p) (hmP p)` and the Γ-fibre
`CommaRect.Eb (qP (Pp p) (hmP p)) (CoCart.pt 1)`; `coreToZero_eq` is the identity
`coreToZero p = (xiIso p).hom ≫ gammaFibreInclude (picardCoreProjection p) 1 ≫ gammaQZeroUnit`
(by `rfl`). `foldBridge_trace` reads the stabilized cut trace of two Γ-fibre edges as the stable
trace of a core loop cutting them; `exists_cut_loop` produces such a loop; `unit_transport_trace`
moves it to a unit mark in the same component.
-/
open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup
open StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PicardCoreUnitCoordinate StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree StableAdams.PLocalStableAdamsConjecture
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.MappingTorusLoopClass StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.PLocalStableAdamsConjecture.GammaBinary
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace

abbrev F4K (p : ℕ) := K (Pp p) (hmP p)
abbrev Eb1 (p : ℕ) := (CommaRect.Eb (qP (Pp p) (hmP p)) (CoCart.pt 1)).toSSet
def xiIso (p : ℕ) : F4K p ≅ Eb1 p :=
  (InvertibleFiberCore.unitFibreIso (Pp p) (hmP p)).symm ≪≫ ComponentSegal.fibreIso (qP (Pp p) (hmP p)) 1

variable (p : ℕ) [Fact p.Prime]

abbrev gFI := gammaFibreInclude (picardCoreProjection p) 1
abbrev zeta := gammaQZeroUnit (StableAdams.EvenPicardSpectrum.picardGamma p)

theorem coreToZero_eq : coreToZero p = (xiIso p).hom ≫ gFI p ≫ zeta p := rfl

theorem xiInv_coreToZero : (xiIso p).inv ≫ coreToZero p = gFI p ≫ zeta p := by
  rw [coreToZero_eq, Iso.inv_hom_id_assoc]

instance : (F4K p).Quasicategory := inferInstance
instance : (StableAdams.EvenPicardSpectrum.picardZero p).Quasicategory := inferInstance

set_option maxHeartbeats 4000000 in
theorem foldBridge_trace {a b : (Eb1 p) _⦋0⦌} (ε₀ ε₁ : (Eb1 p).Edge a b)
    (ell : (Core.LMap ((xiIso p).inv.app _ b) ((xiIso p).inv.app _ b)) _⦋0⦌)
    (hcls : cls (ε₀.map (xiIso p).inv) ≫ cls (cutLoopEdge ell) = cls (ε₁.map (xiIso p).inv)) :
    stableHomotopyGroupMap (Spectrum.qUnitNat.app (StableAdams.EvenPicardSpectrum.picardGamma p).nabla) 1
        (gammaCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p) (ε₀.map (gFI p)) (ε₁.map (gFI p))) =
      stableTrace (picardSpectrum p)
        (positiveLoopPath _ (pushLoop (coreToZero p) _ ell)) := by
  refine (gammaQCutTrace (StableAdams.EvenPicardSpectrum.picardGamma p) (ε₀.map (gFI p)) (ε₁.map (gFI p))).trans ?_
  have hF : gFI p ≫ zeta p = (xiIso p).inv ≫ coreToZero p := (xiInv_coreToZero p).symm
  have step : ∀ (F : Eb1 p ⟶ StableAdams.EvenPicardSpectrum.picardZero p), F = (xiIso p).inv ≫ coreToZero p →
      stableTrace (picardSpectrum p) (positiveEdgeCut (ε₀.map F) (ε₁.map F)) =
        stableTrace (picardSpectrum p)
          (positiveLoopPath _ (pushLoop (coreToZero p) _ ell)) := by
    rintro F rfl
    obtain ⟨t⟩ := (tri_iff (ε₀.map (xiIso p).inv) (cutLoopEdge ell) (ε₁.map (xiIso p).inv)).2 hcls
    have hZ := (tri_iff _ _ _).1 ⟨t.map (coreToZero p)⟩
    have hc := positiveEdgeCut_class_of_comp _ _ _ hZ
    exact stableTrace_eq_of_loopHomotopic _ (Quotient.exact (congrArg CategoryTheory.End.asHom hc))
  exact step (gFI p ≫ zeta p) hF

/-- Every edge of the invertible core is an isomorphism in its homotopy category. -/
theorem core_cls_isIso {x y : (F4K p) _⦋0⦌} (e : (F4K p).Edge x y) : IsIso (cls e) := by
  haveI : SSet.KanComplex (F4K p) := Core.core_kanComplex
  have h : IsEquivEdge e := (Core.isEquivEdge_mk'_iff e).2 (Core.isEquivEdge_kan e.edge)
  exact h

/-- A core loop cutting two parallel core edges. -/
theorem exists_cut_loop {x z : (F4K p) _⦋0⦌} (e₀ e₁ : (F4K p).Edge x z) :
    ∃ ell : (Core.LMap z z) _⦋0⦌, cls e₀ ≫ cls (cutLoopEdge ell) = cls e₁ := by
  haveI := core_cls_isIso p e₀
  obtain ⟨l, hl⟩ := cls_surjective (inv (cls e₀) ≫ cls e₁)
  let ell : (Core.LMap z z) _⦋0⦌ :=
    ⟨l.edge, (show (F4K p).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op l.edge = z by
        rw [← δ_one_eq_const]
        exact l.src_eq), l.tgt_eq.trans (const_zero_zero z).symm⟩
  refine ⟨ell, ?_⟩
  have hc : cls (cutLoopEdge ell) = cls l := congrArg cls (SSet.Edge.ext rfl)
  rw [hc, hl, IsIso.hom_inv_id_assoc]

set_option maxHeartbeats 4000000 in
/-- Transport of a core loop to a unit mark in the same component preserves the stable trace. -/
theorem unit_transport_trace (z : (F4K p) _⦋0⦌) (ell : (Core.LMap z z) _⦋0⦌)
    (u : InvertibleComponents.vertex (qP (Pp p) (hmP p)) 1)
    (hz : SSet.π₀.mk z = SSet.π₀.mk (coreVertex (Pp p) (hmP p) u)) :
    ∃ (e : (F4K p) _⦋1⦌) (he₀ : (F4K p).δ 1 e = z)
      (he₁ : (F4K p).δ 0 e = coreVertex (Pp p) (hmP p) u)
      (σ : (Core.LMap (coreVertex (Pp p) (hmP p) u) (coreVertex (Pp p) (hmP p) u)) _⦋0⦌),
      picardLoopEdgeEquiv (Pp p) (hmP p) _ (SSet.π₀.mk σ) =
          congPath (Pp p) (hmP p) e he₀ he₁ (picardLoopEdgeEquiv (Pp p) (hmP p) z (SSet.π₀.mk ell)) ∧
        stableTrace (picardSpectrum p) (positiveLoopPath _ (pushLoop (coreToZero p) z ell)) =
          stableTrace (picardSpectrum p)
            (positiveLoopPath _ (pushLoop (coreToZero p) (coreVertex (Pp p) (hmP p) u) σ)) := by
  obtain ⟨e, he₀, he₁, σ, hσ⟩ := originalF4UnitTransport p z ell u hz
  refine ⟨e, he₀, he₁, σ, hσ, ?_⟩
  have h := hσ
  rw [picardLoopEdgeEquiv_mk, picardLoopEdgeEquiv_mk] at h
  exact stableTrace_conjugateClass (picardSpectrum p) _ _ _ h.symm

end StableAdams.PLocalStableAdamsConjecture.FoldToUnitLoopTrace
