module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SphereBarToPicard.ZeroSpaceUnitCoordinate
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.SingularNerveGrade
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelTriangle
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.RightLoopClass
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.SelfEquivalenceLoop.StabilizedLabelDegree
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.IntervalParametrization
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgePathPresentation
import StableAdams.AlgebraicTopology.GammaSpace.ParallelEdgeLoopClass.ClosingLoop
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.ApexLoop.LeftLoopEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.RectifiedBarEdge
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.TorusToSphereBar.ApexLoopDegree
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableLoopClass.RoofNaturality

@[expose] public section

/-! The same native unary Adams edge in the literal May bar and its Q-space. -/

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.MappingTorusLoopClass
open StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.PicardFundamentalGroup
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.SectionedFibrationClassification.KBar
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GammaHom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.InversePair StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
open StableAdams.SectionedFibrationClassification.CBar StableAdams.EvenPicardSpectrum StableAdams.EvenPicardSpectrum.MayRectification
open StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace StableAdams.PLocalStableAdamsConjecture

open private sphereBarInclusion unaryToQ from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneSquare.SelfEquivalenceSquare
open private grade_chart from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.GradeStabilization
open private homInv from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.RankGrading.SelfEquivalence.SingularNerveGrade
open private simplex simplex_one from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelTriangle
open private arrowSimplex map_arrowSimplex from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.FrameEdge

variable (p : ℕ) [Fact p.Prime]

local notation "X" => singularLocalTwoSphere p
local notation "Y" => rankOneFactors X rankOne
local notation "lab(" g ")" => psiFrameLabel_stabilizedMayLabel p g 0
local notation "labelEdge(" g ")" => selfEqRankMonoidLabelEdge X 1 (lab(g))

private theorem sphereBarInclusion_chart :
    sphereBarInclusion p ≫ (mayZeroSectionGammaUnaryIso X).hom =
      (selfEqRankMonoidInclusion X 1).singNerveMap := by
  let a := selfEqRankMonoidGradeIso X 1
  let b := mayZeroSectionGammaGradeUnaryIso X 1
  let c := mayZeroSectionGammaGradeInclusion X (unaryNatGrade 1)
  let d := (mayZeroSectionGammaUnaryIso X).hom
  let i := (selfEqUnaryGrade X 1).ι
  have ha : c ≫ d = b.hom ≫ i := grade_chart X 1
  change ((a.hom ≫ b.inv) ≫ c) ≫ d = a.hom ≫ i
  exact (Category.assoc _ _ _).trans ((congrArg ((a.hom ≫ b.inv) ≫ ·) ha).trans
    ((Category.assoc _ _ _).trans (congrArg (a.hom ≫ ·) (b.inv_hom_id_assoc i))))

private theorem nerveMap_eval {A B : KArrowCat.{1}} (F : KArrowFunctor A B)
    (d : SimplexCategoryᵒᵖ) (s : A.singNerve.obj d)
    (t : Convexity.StdSimplex ℝ (Fin (d.unop.len+1))) :
    TopCat.toSSetObjEquiv (B.internalNerve.obj d) d (F.singNerveMap.app d s) t =
      F.levelMap d.unop.len (TopCat.toSSetObjEquiv (A.internalNerve.obj d) d s t) := rfl

private theorem projectedForwardSimplex (g : GK Y) :
    (selfEqRankMonoidInclusion X 1).singNerveMap.app (op ⦋1⦌) (SSet.yonedaEquiv (labelEdge(g))) =
      (epsOne (selfEqDiscreteFixedSmash X).toKPermCat).singNerveMap.app (op ⦋1⦌)
        ((mayMapK (selfEqProj X) (Fin 2) 0).singNerveMap.app (op ⦋1⦌)
          (mayF4OriginalZeroSimplex X rankOne g).val) := by
  let d := op ⦋1⦌
  let Q := selfEqDiscreteFixedSmash X
  let f := epsOne Q.toKPermCat
  let F := selfEqRankMonoidInclusion X 1
  let P := selfEqFixedSmash X
  let E := forwardFrameArrow X rankOne g
  let I := StableAdams.PrincipalizationUnitCorrection.mayGrade rankOne
  let S := zeroRS 1
  let G := mayMapK (selfEqProj X) (Fin 2) 0
  let incl := inclFwd P I S
  let fs := arrowSimplex (incl.morMap E)
  have hs : (rigidEmb P I S).app d (forwardFrameSimplex X rankOne g) = fs :=
    map_arrowSimplex incl E
  have hs' : (mayF4OriginalZeroSimplex X rankOne g).val =
      ((fwdToFiber P rankOne).app d fs).val :=
    congrArg (fun z => ((fwdToFiber P rankOne).app d z).val) hs
  let s := simplex X 1 (fun _ : Fin 1 => lab(g))
  have hsl : SSet.yonedaEquiv (labelEdge(g)) = s := (simplex_one X 1 (lab(g))).symm
  have heq := congrArg (fun z => f.singNerveMap.app d (G.singNerveMap.app d z)) hs'.symm
  refine (congrArg (fun z => F.singNerveMap.app d z) hsl).trans (Eq.trans ?_ heq)
  let C := Q.toKArrowCat
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj d) d).injective
  apply ContinuousMap.ext
  intro t
  let A := selfEqRankMonoidAction X 1
  let L := A.toLevel (PUnit.unit, fun _ : Fin 1 => lab(g))
  have hleft : TopCat.toSSetObjEquiv (A.actionCat.internalNerve.obj d) d s t = L :=
    congrArg (fun c : C(_, _) => c t) (Equiv.apply_symm_apply
      (TopCat.toSSetObjEquiv (A.actionCat.internalNerve.obj d) d) (ContinuousMap.const _ L))
  let e := incl.morMap E
  let C₁ := fwdK P I
  let R := ComposableArrows.mk₁ (C := C₁.Obj)
    (⟨e, rfl, rfl⟩ : (C₁.src e : C₁.Obj) ⟶ (C₁.tgt e : C₁.Obj))
  have hfs : TopCat.toSSetObjEquiv (C₁.internalNerve.obj d) d fs t = R :=
    congrArg (fun c : C(_, _) => c t) (Equiv.apply_symm_apply
      (TopCat.toSSetObjEquiv (C₁.internalNerve.obj d) d) (ContinuousMap.const _ R))
  let σ := ((fwdToFiber P rankOne).app d fs).val
  let CD := mayCatAt P 1
  have hright : TopCat.toSSetObjEquiv (CD.internalNerve.obj d) d σ t = ofFwdLevel R := by
    let jd := TopCat.toSSetObjEquiv (CD.internalNerve.obj d) d
    have hσ : jd σ t = ofFwdLevel (TopCat.toSSetObjEquiv (C₁.internalNerve.obj d) d fs t) :=
      congrArg (fun c : C(_, _) => c t) (Equiv.apply_symm_apply jd _)
    exact hσ.trans (congrArg ofFwdLevel hfs)
  refine (nerveMap_eval F d s t).trans ((congrArg (F.levelMap 1) hleft).trans ?_)
  refine Eq.trans ?_ (nerveMap_eval f d (G.singNerveMap.app d σ) t).symm
  refine Eq.trans ?_ (congrArg (f.levelMap 1) (nerveMap_eval G d σ t)).symm
  refine Eq.trans ?_ (congrArg (fun w => f.levelMap 1 (G.levelMap 1 w)) hright).symm
  change F.levelMap 1 L = f.levelMap 1 (G.levelMap 1 (ofFwdLevel R))
  let L' := F.levelMap 1 L
  let R' := f.levelMap 1 (G.levelMap 1 (ofFwdLevel R))
  let slot := StableAdams.ConnectiveComplexKTheory.MayGamma.oneS
  let a := E.val.val.cv (single slot)
  let b : C.Mor := ⟨1, (PUnit.unit, lab(g))⟩
  have hL : C.arr L' 0 1 (by decide) = b :=
    congrArg F.morMap (A.toLevel_map'_succ (PUnit.unit, fun _ : Fin 1 => lab(g)) (0 : Fin 1))
  have hR : C.arr R' 0 1 (by decide) = (selfEqProj X).morMap a := rfl
  have hgrade : P.morGrade a = 1 := E.val.single_grade slot
  have hlabel : P.labelAt a hgrade = lab(g) :=
    congrArg (fun f => f slot) (forwardFrameArrow_label X rankOne g)
  have hproj : (selfEqProj X).morMap a = b := by
    apply Q.morEquiv.injective
    have hc := morEquiv_eq_coords a hgrade ((P.grade_src a).trans hgrade)
    exact ((selfEqProj X).morEquiv_morMap' a hc).trans
      (congrArg (fun s : SM X 1 =>
        (⟨1, (PUnit.unit, s)⟩ : Σ k, StableAdams.SectionedFibrationClassification.KSpace (Q.V k × Q.M k))) hlabel)
  have ha := hL.trans (hR.trans hproj).symm
  have hsrc (K : C.Level 1) : C.src (C.arr K 0 1 (by decide)) = K.obj 0 :=
    ((K.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) : ArrowCat.Hom C.toArrowCat _ _).src_eq
  have htgt (K : C.Level 1) : C.tgt (C.arr K 0 1 (by decide)) = K.obj 1 :=
    ((K.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))) : ArrowCat.Hom C.toArrowCat _ _).tgt_eq
  apply C.coords_injective 1
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · fin_cases i
    · exact (hsrc L').symm.trans ((congrArg C.src ha).trans (hsrc R'))
    · exact (htgt L').symm.trans ((congrArg C.tgt ha).trans (htgt R'))
  · fin_cases i
    exact ha

private theorem apexSimplex_unaryChart (g : GK Y) :
    (mayZeroSectionGammaUnaryIso X).hom.app (op ⦋1⦌) (mayF4OriginalZeroSimplex X rankOne g) =
      (epsOne (selfEqDiscreteFixedSmash X).toKPermCat).singNerveMap.app (op ⦋1⦌)
        ((mayMapK (selfEqProj X) (Fin 2) 0).singNerveMap.app (op ⦋1⦌)
          (mayF4OriginalZeroSimplex X rankOne g).val) := by
  let d := op ⦋1⦌
  let f := epsOne (selfEqDiscreteFixedSmash X).toKPermCat
  change f.singNerveMap.app d (ap (mayZeroSectionLabelIso X).hom 1 d (mayF4OriginalZeroSimplex X rankOne g)) = _
  exact congrArg (fun a => f.singNerveMap.app d a) (mayZeroSectionLabelIso_mayF4OriginalZeroSimplex X rankOne g)

private theorem labelSimplex_unaryChart (g : GK Y) :
    (mayZeroSectionGammaUnaryIso X).hom.app (op ⦋1⦌)
        ((sphereBarInclusion p).app (op ⦋1⦌) (SSet.yonedaEquiv (labelEdge(g)))) =
      (selfEqRankMonoidInclusion X 1).singNerveMap.app (op ⦋1⦌) (SSet.yonedaEquiv (labelEdge(g))) := by
  change (sphereBarInclusion p ≫ (mayZeroSectionGammaUnaryIso X).hom).app (op ⦋1⦌)
    (SSet.yonedaEquiv (labelEdge(g))) = _
  exact congrArg (fun k => k.app (op ⦋1⦌) (SSet.yonedaEquiv (labelEdge(g)))) (sphereBarInclusion_chart p)

/-- The actual one-object bar edge of the selected native frame is its
literal unary May apex edge under the source inclusion of the lower comparison. -/
theorem placNativeAdamsBarLoop_unarySimplex (g : GK Y) :
    (sphereBarInclusion p).app (op ⦋1⦌) (SSet.yonedaEquiv (labelEdge(g))) =
      mayF4OriginalZeroSimplex X rankOne g := by
  let e := mayZeroSectionGammaUnaryIso X
  let d := op ⦋1⦌
  let x := (sphereBarInclusion p).app d (SSet.yonedaEquiv (labelEdge(g)))
  let y := mayF4OriginalZeroSimplex X rankOne g
  have ha := (labelSimplex_unaryChart p g).trans ((projectedForwardSimplex p g).trans
    (apexSimplex_unaryChart p g).symm)
  exact (homInv e d x).symm.trans ((congrArg (fun z => e.inv.app d z) ha).trans (homInv e d y))

local notation "T" => mayZeroSectionSpectrum p
private abbrev U := PtSSet.toSSet.{1}
private abbrev barToZero := sphereBarInclusion p ≫ U.map (mayZeroSectionGamma X).nablaZeroIso.inv
private abbrev barToOmega := rz (placRankOneSphereBarToLiteralOmegaSimplicial p)

private abbrev barMark := StableAdams.LocalizedTwoSphere.PositiveBar.positiveBasepoint (SM X 1) kcont_mul_seq

/-- The forward edge of the native Adams label in the actual unary sphere bar. -/
abbrev placNativeAdamsBarLoop (g : GK Y) : Path (barMark p) (barMark p) :=
  selfEqRankMonoidRealLoop X 1
    (vertex ((TopCat.toSSetObjEquiv (TopCat.of (SM X 1)) (op ⦋0⦌)).symm
      (ContinuousMap.const _ (lab(g)))))

private theorem barLoop_unary_apply (g : GK Y) (t : unitInterval) :
    rz (sphereBarInclusion p) (placNativeAdamsBarLoop p g t) = realizedEdge (mayF4OriginalLoopEdge p rankOne g) t := by
  let w := segP (0 : Fin 2) 1 t
  let ι : (Δ[1] : SSet.{1}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  have h : StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo.{1} t = simplex ι w := by
    rw [StableAdams.ArithmeticFractureSquare.SingRealHomotopy.intervalHomeo_eq_spectrum]
    refine Eq.trans ?_ (ComponentMonoidGroupCompletion.NablaEdge.simplex_iota w).symm
    change stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm t) = stdSimplexHomeo 1 w
    apply congrArg (stdSimplexHomeo 1)
    rw [ComponentMonoidGroupCompletion.NablaEdge.symm_interval]
    change SingularMul.seg t = stdSimplex.map ![(0 : Fin 2), 1] (SingularMul.seg t)
    have he : ![(0 : Fin 2), 1] = id := by funext i; fin_cases i <;> rfl
    rw [he, stdSimplex.map_id_apply]
  refine (congrArg (rz (sphereBarInclusion p)) (selfEqRankMonoidRealLoop_label X 1 (lab(g)) t)).trans ?_
  refine (congrArg (fun z => rz (sphereBarInclusion p) (rz (labelEdge(g)) z)) h).trans ?_
  have h₁ := congrArg (fun k : C(_, _) => k w) (EdgePathPresentation.EdgePres.simplex_naturality (labelEdge(g)) ι)
  refine (congrArg (rz (sphereBarInclusion p)) h₁.symm).trans ?_
  have h₂ := congrArg (fun k : C(_, _) => k w)
    (EdgePathPresentation.EdgePres.simplex_naturality (sphereBarInclusion p) (SSet.yonedaEquiv (labelEdge(g))))
  refine h₂.symm.trans ?_
  exact congrArg (fun a => simplex a w) (placNativeAdamsBarLoop_unarySimplex p g)

private theorem barToOmega_apply (z : _) :
    barToOmega p z = (realMap (T).qUnitHom 0).f (rz (barToZero p) z) := by
  have h : placRankOneSphereBarToLiteralOmegaSimplicial p =
      barToZero p ≫ U.map ((T).qUnitHom.f 0) := by
    change (sphereBarInclusion p) ≫ U.map (SegalGroupCompletionComparison.srcCmp (mayZeroSectionGamma X)) = _
    rw [SegalGroupCompletionComparison.srcCmp, Functor.map_comp, Category.assoc]
    rfl
  exact (congrArg (fun f => rz f z) h).trans (rz_comp_apply _ _ z).symm

/-- Through the actual lower map into May Q, the unary bar loop has the
stable trace of the same native apex on its original May side. -/
private theorem barLoop_replacementTrace (g : GK Y) :
    let u := placNativeAdamsBarLoop p g
    let x := rz (barToZero p) (barMark p)
    let h := barToOmega_apply p (barMark p)
    replacementTraceEquiv T x
      (FundamentalGroup.fromPath ⟦(u.map (barToOmega p).continuous).cast h.symm h.symm⟧) =
      Multiplicative.ofAdd (stableTrace T ((originalMayF4ApexLoop p rankOne g).map
        (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous)) := by
  let u := placNativeAdamsBarLoop p g
  let v := u.map (rz (barToZero p)).continuous
  let h := barToOmega_apply p (barMark p)
  have hu : (u.map (barToOmega p).continuous).cast h.symm h.symm =
      v.map (realMap (T).qUnitHom 0).f.continuous := by
    apply Path.ext
    funext t
    exact barToOmega_apply p (u t)
  change replacementTraceEquiv T (rz (barToZero p) (barMark p))
    (FundamentalGroup.fromPath ⟦(u.map (barToOmega p).continuous).cast h.symm h.symm⟧) = _
  rw [hu, replacementTraceEquiv_map_loop T v]
  apply congrArg Multiplicative.ofAdd
  refine Eq.trans ?_ (originalMayF4ApexLoop_leftTrace_loop p rankOne g).symm
  apply stableTrace_ext T
  intro t
  let f := U.map (mayZeroSectionGamma X).nablaZeroIso.inv
  change rz (barToZero p) (u t) = realizedEdge ((mayF4OriginalLoopEdge p rankOne g).map f) t
  exact (rz_comp_apply (sphereBarInclusion p) f (u t)).symm.trans
    ((congrArg (rz f) (barLoop_unary_apply p g t)).trans (realizedEdge_apply_map f _ t))

private theorem qTrace_cast {x y : SSet.toTop.obj (PtSSet.toSSet.obj ((T).qSpectrum.E 0))}
    (h : x = y) (u : Path x x) :
    placQZeroTrace T x (FundamentalGroup.fromPath ⟦u⟧) =
      placQZeroTrace T y (FundamentalGroup.fromPath ⟦u.cast h.symm h.symm⟧) := by
  cases h
  rfl

/-- The unary constant-label loop at the actual May Q image point has the
ordered trace of the original apex loop of the same selected frame. -/
theorem placNativeAdamsBarLoop_toLiteralOmega_trace (g : GK Y) :
    placQZeroTrace T (barToOmega p (barMark p))
      (FundamentalGroup.map (barToOmega p) (barMark p)
        (FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧)) =
      Multiplicative.ofAdd (stableTrace T ((originalMayF4ApexLoop p rankOne g).map
        (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous)) := by
  let u := placNativeAdamsBarLoop p g
  let h := barToOmega_apply p (barMark p)
  exact (qTrace_cast p h (u.map (barToOmega p).continuous)).trans
    (barLoop_replacementTrace p g)

/-- The actual lower comparison into the literal May Q-space carries the
forward unary edge of the selected Adams frame to unit (q). -/
theorem placNativeAdamsBarLoop_toLiteralOmega_units (q : ℕ) [Fact q.Prime] (hpq : p ≠ q)
    {g : GK Y} (hg : IsPsiFrameLabel p q hpq g) :
    placLiteralMayOmegaPiOneUnits p (barToOmega p (barMark p))
      (FundamentalGroup.map (barToOmega p) (barMark p)
        (FundamentalGroup.fromPath ⟦placNativeAdamsBarLoop p g⟧)) = primeLocalUnit p q hpq := by
  rw [placLiteralMayOmegaPiOneUnits_apply, placNativeAdamsBarLoop_toLiteralOmega_trace,
    mayZeroSectionSpectrumQCoordEquiv_apply]
  change Additive.toMul (placEvenStableQCoordEquiv p
    (stableHomotopyGroupHoMap 1 (mayToEvenPicardHo p) (stableTrace T
      ((originalMayF4ApexLoop p rankOne g).map (realMap (sphereMayOperatorBarToZeroSection p) 0).f.continuous)))) = _
  rw [stableTrace_roof]
  exact placNativeAdamsFrame_apex_degree p q hpq hg

end StableAdams.PLocalStableAdamsConjecture
