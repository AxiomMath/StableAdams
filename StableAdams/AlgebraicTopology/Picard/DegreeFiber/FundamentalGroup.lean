module

public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.HomotopyCategoryComparison
public import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.HomotopyComp
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.MappingSpace
public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.FamilyEdgeClass
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat
open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.PicardGammaSpace StableAdams.PicardFundamentalGroup StableAdams.PicardCoreUnitCoordinate StableAdams.AlgebraicPermutativeCategories.PicardCore

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (d : ℤ)

private abbrev degreeCore := originalPicardCoreDegreeFiber p d
private abbrev inc := originalPicardCoreDegreeFiberInclusion p d
private abbrev toFibre := originalPicardDegreeToFibre p d
private abbrev P := presentation p
private abbrev M := monoidalPresentation p

private abbrev vertexObject (x : (degreeCore p d) _⦋0⦌) : h2 (fibre p) :=
  SSet.Truncated.HomotopyCategory₂.mk ((toFibre p d).app (op ⦋0⦌) x)

private theorem degreeLoopAut_bijective (x : (degreeCore p d) _⦋0⦌) :
    letI := originalPicardCoreDegreeFiber_kan p d
    Function.Bijective (loopAut (toFibre p d) x) := by
  let := originalPicardCoreDegreeFiber_kan p d
  let := core_kan p
  let j := inc p d
  let y := j.app (op ⦋0⦌) x
  let F := NLMap.lmapMap j x x
  let := originalPicardCoreDegreeFiber_lmapMap_isIso p d x x
  have bij : Function.Bijective (SSet.mapπ₀ F) :=
    (SSetW.isWeakEquivalence_of_isIso F).bijective_mapπ₀
  let e := unitLoopCoordinate (P p) (M p) y
  have align : (loopAut (toFibre p d) x : (Core.LMap x x).π₀ → Aut (vertexObject p d x)) =
      e ∘ SSet.mapπ₀ F := by
    funext a
    induction a using SSet.π₀.rec with
    | mk σ =>
      apply CategoryTheory.Aut.ext
      apply Iso.ext
      change (loopAut (toFibre p d) x (SSet.π₀.mk σ)).asIso.hom =
        (e (SSet.mapπ₀ F (SSet.π₀.mk σ))).asIso.hom
      rw [loopAut_mk_hom, SSet.mapπ₀_mk, unitLoopCoordinate_mk_hom]
      exact congrArg cls (SSet.Edge.ext rfl)
  exact align ▸ e.bijective.comp bij

/-- The fundamental group of the actual Picard degree fibre, based at a
marked vertex, is the automorphism group in the original localized
unary spectrum category at the same vertex. -/
def originalPicardDegreeFundamentalAut (x : (degreeCore p d) _⦋0⦌) :
    FundamentalGroup (SSet.toTop.obj (degreeCore p d)) (RealizationPiZero.vertex x) ≃*
      Aut ((Φ p).obj (vertexObject p d x)) :=
  letI := originalPicardCoreDegreeFiber_kan p d
  (leftMappingLoopEquiv x).symm.trans <|
    (MulEquiv.ofBijective (loopAut (toFibre p d) x) (degreeLoopAut_bijective p d x)).trans <|
      (Functor.FullyFaithful.ofFullyFaithful (Φ p)).autMulEquivOfFullyFaithful (vertexObject p d x)

theorem originalPicardDegreeFundamentalAut_edgeLoop (x : (degreeCore p d) _⦋0⦌)
    (σ : (Core.LMap x x) _⦋0⦌) :
    (originalPicardDegreeFundamentalAut p d x (edgeLoop x σ)).asIso.hom =
      (Φ p).map (cls ((cutLoopEdge σ).map (toFibre p d))) := by
  let := originalPicardCoreDegreeFiber_kan p d
  rw [← leftMappingLoopEquiv_mk x σ]
  unfold originalPicardDegreeFundamentalAut
  simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  change (Φ p).map (loopAut (toFibre p d) x (SSet.π₀.mk σ)).asIso.hom = _
  rw [loopAut_mk_hom]
  exact congrArg (fun e => (Φ p).map (cls e)) (SSet.Edge.ext rfl)

/-- The same coordinate on the singleton-cube homotopy group. -/
def originalPicardDegreePiOneAut (x : (degreeCore p d) _⦋0⦌) :
    HomotopyGroup (Fin 1) (SSet.toTop.obj (degreeCore p d)) (RealizationPiZero.vertex x) ≃*
      Aut ((Φ p).obj (vertexObject p d x)) :=
  HomotopyGroup.pi1MulEquivFundamentalGroup.trans (originalPicardDegreeFundamentalAut p d x)

theorem originalPicardDegreePiOneAut_path (x : (degreeCore p d) _⦋0⦌)
    (l : Path (RealizationPiZero.vertex x) (RealizationPiZero.vertex x)) :
    originalPicardDegreePiOneAut p d x
      (unitFinEquiv _ (pathComponentsEquiv _ (ZerothHomotopy.mk l))) =
        originalPicardDegreeFundamentalAut p d x (FundamentalGroup.fromPath ⟦l⟧) := by
  have align : unitFinEquiv _ (pathComponentsEquiv _ (ZerothHomotopy.mk l)) =
      HomotopyGroup.pi1MulEquivFundamentalGroup.symm (FundamentalGroup.fromPath ⟦l⟧) := by
    apply congrArg Quotient.mk''
    apply GenLoop.ext
    intro t
    rfl
  rw [align, originalPicardDegreePiOneAut, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

end StableAdams.EvenPicardSpectrum.MayRectification
