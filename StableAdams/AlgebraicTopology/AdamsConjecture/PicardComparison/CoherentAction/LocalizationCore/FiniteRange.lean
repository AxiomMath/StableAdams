module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyUnit
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyRange
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreLift
import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.SimplicialComplex.Cell
import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import all TauCeti.AlgebraicTopology.Singular.Subdivision.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.RealizationBijective
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LoopSpace.RealizedEvaluation
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.IntervalParametrization
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.Bijective
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopEvaluation

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.MappingSpace
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.ConnectiveComplexKTheory.ContData StableAdams.SmashingLocalization
open StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
open StableAdams.ConnectiveComplexKTheory.SymStab (centralModelStructure WJp)
open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

private theorem loop_square_higher_bijective {S B Z : Type u}
    [TopologicalSpace S] [TopologicalSpace B] [TopologicalSpace Z]
    {s : S} {b : B} {z : Z} (f : C(B, Z)) (hf : f b = z)
    (a : C(S, Path b b)) (ha : a s = Path.refl b)
    (c : C(S, Path z z)) (hc : c s = Path.refl z)
    (square : ∀ t, pathPost f hf (a t) = c t) (n : ℕ)
    (left : Function.Bijective (basedHomotopyGroupMap (N := Fin (n + 1)) a ha))
    (right : Function.Bijective (basedHomotopyGroupMap (N := Fin (n + 1)) c hc)) :
    Function.Bijective (hgMap (N := Fin (n + 2)) f hf) := by
  let A := basedHomotopyGroupMap (N := Fin (n + 1)) a ha
  let Cg := basedHomotopyGroupMap (N := Fin (n + 1)) c hc
  let p := pathPost f hf
  let hp := pathPost_refl f hf
  let P := basedHomotopyGroupMap (N := Fin (n + 1)) p hp
  have eq : P ∘ A = Cg := by
    funext q
    induction q using Quotient.inductionOn with
    | h γ =>
      exact congrArg (Quotient.mk _) (Subtype.ext (ContinuousMap.ext fun t => square (γ.1 t)))
  have hP := (Function.Bijective.of_comp_iff P left).mp (eq.symm ▸ right)
  let U := loopShiftMulEquiv n b
  let V := loopShiftMulEquiv n z
  have nat : (V : _ → _) ∘ P = hgMap (N := Fin (n + 2)) f hf ∘ U := by
    funext q
    change V (basedHomotopyGroupMap p hp q) = _
    rw [← ComponentMonoidGroupCompletion.hgMap_eq_based]
    exact loopShiftMulEquiv_natural n f hf q
  exact (Function.Bijective.of_comp_iff _ U.bijective).mp (nat ▸ V.bijective.comp hP)

open private O qcat from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamily
open private sourceMark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyUnit
open private core_rt rt from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.LoopFamilyRange
open private test test_based test_comp_left from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.StableRange.LevelZeroPostcomposition
attribute [local instance] symSimplicial

private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p
private abbrev Rank (p : ℕ) [Fact p.Prime] (m : ℕ) := (selfEqRankMonoidAction (X p) (m + 1)).actionCat.singNerve
private abbrev SingLabels (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  TopCat.toSSet.obj (TopCat.of (SM (X p) (m + 1)))
private abbrev CCore (p : ℕ) : SSet.{1} := core (hcNerve.{1,1} (O p))
private abbrev barMark (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  positiveBaseVertex (SM (X p) (m + 1)) kcont_mul_seq
private abbrev centralMark (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  nativePositiveCentralCoreVertex (X p) p m
private abbrev rankLoop (p : ℕ) [Fact p.Prime] (m : ℕ) :=
  selfEqRankMonoidRealLoop (X p) (m + 1)

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
  (b : Rank p m ⟶ CCore p)
  (hb : SSet.toTop.map b (vertex (barMark p m)) = vertex (centralMark p m))

private abbrev centralLoop :
    C(SSet.toTop.obj (SingLabels p m), Path (vertex (centralMark p m)) (vertex (centralMark p m))) :=
  (fmapLoopRealEvaluation (centralMark p m)).comp
    (SSet.toTop.map (nativePositiveCentralCoreLoopFamily (X p) p m)).hom

private theorem labelRealMark :
    SSet.toTop.map (nativePositiveCentralCoreLoopFamily (X p) p m) (vertex (sourceMark (X p) m)) =
      vertex (fmapLoopMark (centralMark p m)) :=
  (vertex_naturality _ _).symm.trans (congrArg vertex
    (nativePositiveCentralCoreLoopFamily_mark (X p) p m))

private theorem centralLoop_mark :
    centralLoop p m (vertex (sourceMark (X p) m)) = Path.refl (vertex (centralMark p m)) := by
  change fmapLoopRealEvaluation (centralMark p m)
    (SSet.toTop.map (nativePositiveCentralCoreLoopFamily (X p) p m) (vertex (sourceMark (X p) m))) = _
  rw [labelRealMark, fmapLoopRealEvaluation_mark]

/-- The realized marked edge comparison gives the finite range of the
actual reflected action on the diagonal rank bar. -/
theorem nativeMayPureReflectedCore_realPi_bijective_of_loopSquare
    (square : ∀ t : SSet.toTop.obj (SingLabels p m),
      pathPost (SSet.toTop.map b).hom hb (rankLoop p m t) = centralLoop p m t)
    (n : ℕ) (hr : n + 3 ≤ 2 * (m + 1)) :
    Function.Bijective (realVertexMapPi b (barMark p m) (n + 2)) := by
  let := centralModelStructure p
  let := qcat p
  let : KanComplex (CCore p) := core_kanComplex
  let x := vertex (sourceMark (X p) m)
  have ha : rankLoop p m x = Path.refl (vertex (barMark p m)) := singularPositiveLoop_unit _ _
  have left := bijective_basedHomotopyGroupMap (rankLoop p m) ha
    ((selfEqRankMonoidRealLoop_weak (X p) (m + 1)).2 n x)
  let g := nativePositiveCentralCoreLoopFamily (X p) p m
  have hg : test n (SSet.toTop.map g).hom x :=
    core_rt (X p) p m n (originalMayCentralHigher_bijective p m n hr)
  have he := (fmapLoopRealEvaluation_weak (centralMark p m)).2 n (vertex (fmapLoopMark (centralMark p m)))
  have hEval : test n (fmapLoopRealEvaluation (centralMark p m)) ((SSet.toTop.map g).hom x) := by
    have e : (SSet.toTop.map g).hom x = vertex (fmapLoopMark (centralMark p m)) := labelRealMark p m
    rw [e]
    exact he
  have hcomp : test n (centralLoop p m) x := (test_comp_left n _ _ _ hEval).mpr hg
  have right := (test_based n (centralLoop p m) (centralLoop_mark p m)).mpr hcomp
  have h := loop_square_higher_bijective _ hb _ ha _ (centralLoop_mark p m) square n left right
  exact (bijective_hgMap_iff _ (vertex_naturality b _).symm).mpr
    ((bijective_hgMap_iff _ hb).mp h)

open private first_mark from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.DegreeFiberStage.HomotopyGroupMap

/-- The verified range passes to the actual subdivided pure comparison into
the localization core. This is the endpoint used by the rank-stage prism. -/
theorem nativeMayPureReflectedSubdivision_realPi_bijective_of_loopSquare
    (square : ∀ t : SSet.toTop.obj (SingLabels p m),
      pathPost (SSet.toTop.map b).hom hb (rankLoop p m t) = centralLoop p m t)
    (n : ℕ) (hr : n + 3 ≤ 2 * (m + 1)) :
    Function.Bijective (realVertexMapPi
      (firstVertexMap (Rank p m) ≫ b ≫ nativeCentralLiftedCorePsi p)
      (selfEqRankBarSubdivisionVertex p (m + 1)) (n + 2)) := by
  let a := selfEqRankBarSubdivisionVertex p (m + 1)
  let f := firstVertexMap (Rank p m)
  let c := nativeCentralLiftedCorePsi p
  have eq : SSet.toTop.map f (vertex a) = vertex (barMark p m) := first_mark p (m + 1)
  have h := (bijective_hgMap_iff _ (vertex_naturality b (barMark p m)).symm).mp
    (nativeMayPureReflectedCore_realPi_bijective_of_loopSquare p m b hb square n hr)
  apply (bijective_hgMap_iff _ (vertex_naturality (f ≫ b ≫ c) a).symm).mpr
  change Function.Bijective (homotopyGroupMap (Fin (n + 2)) (SSet.toTop.map (f ≫ b ≫ c)).hom (vertex a))
  rw [StableAdams.SectionedFibrationClassification.SimpWeak.toTop_comp_hom, StableAdams.SectionedFibrationClassification.SimpWeak.toTop_comp_hom,
    homotopyGroupMap_comp, homotopyGroupMap_comp]
  have hb' : Function.Bijective (homotopyGroupMap (Fin (n + 2)) (SSet.toTop.map b).hom
      ((SSet.toTop.map f) (vertex a))) := by rw [eq]; exact h
  exact ((nativeCentralLiftedCorePsi_weak p).2 (n + 1) _).comp
    (hb'.comp ((firstVertexMap_weak (Rank p m)).2 (n + 1) (vertex a)))

open private large nerve toLarge from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.CoreLift

set_option maxHeartbeats 1500000 in
/-- The pure geometric action supplies an exact core-valued subdivision
endpoint together with its original stable range. -/
theorem originalMayPureReflectedSubdivision_with_finiteRange
    (laws : NativeMayRawRankLabelLaws (X p) m (nativePositiveEnrichedSingMap (X p) m)) :
    letI := centralModelStructure p
    letI := qcat p
    ∃ (action : Rank p m ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p))
      (comparison : selfEqRankBarSubdivision p (m + 1) ⟶
        (core (LocalizedFunctorJHomotopy.LL.{0,1} (WJp p)) : SSet.{1})),
      action ≫ nativeCentralRawNerve p = nativeMayRawRankAction m laws ∧
      comparison ≫ (core (LocalizedFunctorJHomotopy.LL.{0,1} (WJp p))).ι =
        firstVertexMap (Rank p m) ≫ action ≫ DiscreteHc.hcMap (nativeCentralReflected p) ≫
          nativeCentralPsi p ∧
      ∀ n, n + 3 ≤ 2 * (m + 1) → Function.Bijective
        (realVertexMapPi comparison (selfEqRankBarSubdivisionVertex p (m + 1)) (n + 2)) := by
  let := centralModelStructure p
  let := qcat p
  obtain ⟨a,b,ha,hb,he⟩ := nativeMayPureReflectedCore_realLoop (X p) p m laws
  let f := firstVertexMap (Rank p m)
  let c := nativeCentralLiftedCorePsi p
  let cv := centralMark p m
  have hEval (s : SSet.toTop.obj (SingLabels p m)) (t : unitInterval) :
      SSet.toTop.map b (rankLoop p m s t) = centralLoop p m s t := by
    change _ = fmapLoopRealEvaluation cv
      (SSet.toTop.map (nativePositiveCentralCoreLoopFamily (X p) p m) s) t
    rw [fmapLoopRealEvaluation_apply]
    have h' := he s t
    unfold realPrism at h'
    simp only [ContinuousMap.coe_mk] at h'
    rw [StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo_eq_spectrum] at h'
    exact h'
  let mark := vertex (sourceMark (X p) m)
  have hmark : SSet.toTop.map b (vertex (barMark p m)) = vertex cv := by
    have h := hEval mark 0
    rw [(rankLoop p m mark).source, (centralLoop p m mark).source] at h
    exact h
  have hLoop (s : SSet.toTop.obj (SingLabels p m)) :
      pathPost (SSet.toTop.map b).hom hmark (rankLoop p m s) = centralLoop p m s := by
    apply Path.ext
    funext t
    rw [pathPost_apply]
    exact hEval s t
  refine ⟨a, f ≫ b ≫ c, ha, ?_, fun n hn =>
    nativeMayPureReflectedSubdivision_realPi_bijective_of_loopSquare p m b hmark hLoop n hn⟩
  simp only [Category.assoc, c, nativeCentralLiftedCorePsi_ι]
  rw [← Category.assoc b, hb]
  simp only [f, toLarge, Category.assoc, Iso.inv_hom_id_assoc]

end StableAdams.EvenPicardSpectrum.MayRectification
