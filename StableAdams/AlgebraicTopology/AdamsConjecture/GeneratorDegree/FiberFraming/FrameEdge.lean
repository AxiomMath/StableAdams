module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.FrameTransport.ClassifyingMap
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.InversePairMayComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

private abbrev d₀ := Opposite.op (SimplexCategory.mk 0)
private abbrev d₁ := Opposite.op (SimplexCategory.mk 1)

private def arrowSimplex {B : KArrowCat.{u}} (e : B.Mor) : B.singNerve.obj d₁ :=
  (TopCat.toSSetObjEquiv (B.internalNerve.obj d₁) d₁).symm
    (ContinuousMap.const _ (ComposableArrows.mk₁
      (⟨e, rfl, rfl⟩ : (B.src e : B.Obj) ⟶ (B.tgt e : B.Obj))))

private theorem map_arrowSimplex {B D : KArrowCat.{u}} (F : KArrowFunctor B D) (e : B.Mor) :
    F.singNerveMap.app d₁ (arrowSimplex e) = arrowSimplex (F.morMap e) := by
  apply (TopCat.toSSetObjEquiv (D.internalNerve.obj d₁) d₁).injective
  change (F.nerveMap.app d₁).hom.comp (TopCat.toSSetObjEquiv _ d₁ (arrowSimplex e)) =
    TopCat.toSSetObjEquiv _ d₁ (arrowSimplex (F.morMap e))
  simp only [arrowSimplex, Equiv.apply_symm_apply]
  ext1 t
  change F.levelMap 1 (ComposableArrows.mk₁ _) = ComposableArrows.mk₁ _
  apply ComposableArrows.ext₁ (F.src_morMap e).symm (F.tgt_morMap e).symm
  apply ArrowCat.hom_ext
  exact (ArrowCat.eqToHom_comp_comp_eqToHom_val (F.src_morMap e).symm
    (⟨F.morMap e, rfl, rfl⟩ : (D.src (F.morMap e) : D.Obj) ⟶ (D.tgt (F.morMap e) : D.Obj))
    (F.tgt_morMap e)).symm

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (J : Vec 1)

private abbrev P : FixedSmashData.{u} := selfEqFixedSmash X
private abbrev S := zeroRS 1
private abbrev B := rigidBar (RF.obj A) X J S
private abbrev Enr := mayRigSObjKE (P X)
private abbrev Fwd := mayRigSObjK (P X)

private def c : RigidObCoord (P X) (mayGrade J) S := (ptVS (P X) (mayGrade J) S, 1)

private abbrev forget : KArrowFunctor (B A X J) (rigidPtBar (P X) (mayGrade J) S) :=
  (KB.kCoefForget (rigidAction (P X) (mayGrade J) S)
    (coefToPt X J (RF.obj A)) (fun _ _ => rfl)).functor

variable (g : GK (rankOneFactors X J))
variable (p : PE (rankOneFactors X J) (replacementDiagram A J ⋙ SSet.toTop))

/-- The corrected bar's literal arrow from the acted-on frame to the selected frame. -/
def correctedFrameSimplex : (B A X J).singNerve.obj d₁ :=
  arrowSimplex (B := B A X J) (c X J, frameLabel X J g, p)

/-- The original forward rigid arrow with the selected object and frame label. -/
def forwardFrameArrow : (fwdRigidK (P X) (mayGrade J) S).Mor :=
  (WS (P X) (mayGrade J) S).morMap
    ((rigidMorHomeo₂ (P X) (mayGrade J) S).symm (c X J, frameLabel X J g))

/-- The original forward arrow's singleton labels are precisely the coordinates of `g`. -/
theorem forwardFrameArrow_label :
    (outCoord (forwardFrameArrow X J g).1).1 = labOf X J g := by
  let e := rigidMorHomeo₂ (P X) (mayGrade J) S
  let a : KSpace (RigidMorCoord (P X) (mayGrade J) S) := (c X J, frameLabel X J g)
  exact congrArg (fun q : KSpace (RigidMorCoord (P X) (mayGrade J) S) => q.2.1)
    (e.apply_symm_apply a)

/-- The literal diagonal one-simplex associated to the forward arrow. -/
def forwardFrameSimplex : (((Fwd X).X.sec 1 J).obj S).obj d₁ :=
  arrowSimplex (forwardFrameArrow X J g)

/-- The actual comparison sends the corrected edge to the literal forward simplex. -/
theorem frameJ_correctedFrameSimplex :
    (frameJ A X J S).app d₁ (correctedFrameSimplex A X J g p) =
      forwardFrameSimplex X J g := by
  change (WS (P X) (mayGrade J) S).singNerveMap.app d₁
    ((rigCoordF (P X) (mayGrade J) S).singNerveMap.app d₁
      ((forget A X J).singNerveMap.app d₁ (correctedFrameSimplex A X J g p))) = _
  let f := forget A X J
  let q := rigCoordF (P X) (mayGrade J) S
  let w := WS (P X) (mayGrade J) S
  let e : (B A X J).Mor := (c X J, frameLabel X J g, p)
  exact (congrArg (fun z => w.singNerveMap.app d₁ (q.singNerveMap.app d₁ z))
    (map_arrowSimplex f e)).trans
    ((congrArg (fun z => w.singNerveMap.app d₁ z) (map_arrowSimplex q (f.morMap e))).trans
      (map_arrowSimplex w (q.morMap (f.morMap e))))

/-- The same marked vertex is tracked by the literal coefficient and forward comparisons. -/
theorem frameJ_marked_vertex :
    (frameJ A X J S).app d₀ ((B A X J).singBase (c X J, p) d₀) =
      (fwdRigidK (P X) (mayGrade J) S).singBase
        ((WS (P X) (mayGrade J) S).obMap
          ((rigidObHomeo (P X) (mayGrade J) S).symm (c X J))) d₀ := by
  change (WS (P X) (mayGrade J) S).singNerveMap.app d₀
    ((rigCoordF (P X) (mayGrade J) S).singNerveMap.app d₀
      ((forget A X J).singNerveMap.app d₀ ((B A X J).singBase (c X J, p) d₀))) = _
  let f := forget A X J
  let q := rigCoordF (P X) (mayGrade J) S
  let w := WS (P X) (mayGrade J) S
  let b : (B A X J).Ob := (c X J, p)
  exact (congrArg (fun z => w.singNerveMap.app d₀ (q.singNerveMap.app d₀ z))
    (f.singNerveMap_base b d₀)).trans
    ((congrArg (fun z => w.singNerveMap.app d₀ z) (q.singNerveMap_base (f.obMap b) d₀)).trans
      (w.singNerveMap_base (q.obMap (f.obMap b)) d₀))

private abbrev unitAt (M : RigSObj.{u}) (J : Vec 1) := (secNat (ηR.app M) 1 J).app S
private abbrev replacedWAt := (secNat (RF.map (wHom (P X))) 1 J).app S

/-- Strict comparison on the entire supplied F3 diagram and its marked simplex and vertex. -/
theorem frame_relative_forward {K : SSet.{u}}
    (diagram : K ⟶ (B A X J).singNerve)
    (edge : K.obj d₁) (base : K.obj d₀)
    (he : diagram.app d₁ edge = correctedFrameSimplex A X J g p)
    (hb : diagram.app d₀ base = (B A X J).singBase (c X J, p) d₀) :
    (diagram ≫ frameJpm A X J S ≫ unitAt (Enr X) J ≫ replacedWAt X J =
      diagram ≫ frameJ A X J S ≫ unitAt (Fwd X) J) ∧
    ((diagram ≫ frameJ A X J S ≫ unitAt (Fwd X) J).app d₁ edge =
      (unitAt (Fwd X) J).app d₁ (forwardFrameSimplex X J g)) ∧
    ((diagram ≫ frameJ A X J S ≫ unitAt (Fwd X) J).app d₀ base =
      (unitAt (Fwd X) J).app d₀ ((fwdRigidK (P X) (mayGrade J) S).singBase
        ((WS (P X) (mayGrade J) S).obMap
          ((rigidObHomeo (P X) (mayGrade J) S).symm (c X J))) d₀)) := by
  have h := congrArg (fun f : Enr X ⟶ RF.obj (Fwd X) => (secNat f 1 J).app S)
    (ηR.naturality (wHom (P X)))
  change (rigHomW (P X)).φ 1 J S ≫ unitAt (Fwd X) J = unitAt (Enr X) J ≫ replacedWAt X J at h
  constructor
  · exact (congrArg (fun f => diagram ≫ frameJpm A X J S ≫ f) h.symm).trans
      (congrArg (diagram ≫ ·) (Category.assoc _ _ _).symm)
  constructor
  · change (unitAt (Fwd X) J).app d₁ ((frameJ A X J S).app d₁ (diagram.app d₁ edge)) = _
    rw [he, frameJ_correctedFrameSimplex]
  · change (unitAt (Fwd X) J).app d₀ ((frameJ A X J S).app d₀ (diagram.app d₀ base)) = _
    rw [hb, frameJ_marked_vertex]

end StableAdams.RankOneFiberDegree
