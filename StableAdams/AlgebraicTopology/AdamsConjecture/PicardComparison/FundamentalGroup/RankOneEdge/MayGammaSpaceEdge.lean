module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.GammaHom
open StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.PrincipalizationUnitCorrection
open StableAdams.RankOneFiberDegree

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev d₁ := op ⦋1⦌
private abbrev S := zeroRS 1

private theorem embed_section_app {G G' : GradedGamma.{1}} {U : RigS G} {V : RigS G'}
    (h : RigSHom U V) (n : ℕ) (I : Vec n) (T : RS n) (K : SimplexCategoryᵒᵖ)
    (τ : ((U.sec n I).obj T).obj K) :
    ap h.base.f n K ((U.emb n I T).app K τ).1 =
      ((V.emb n I T).app K ((h.φ n I T).app K τ)).1 :=
  congrArg Subtype.val (RigS.appEq (h.φ_emb n I T).symm K τ)

variable (X : PtSSet.{1}) (J : Vec 1) (g : GK (rankOneFactors X J))

private abbrev P := selfEqFixedSmash X
private abbrev Q := selfEqDiscreteFixedSmash X

def mayF4OriginalZeroSimplex : ((mayZeroSectionGamma X).obj.obj (FinPt.of 1)).obj d₁ :=
  ⟨((mayEmb (P X) 1 J S).app d₁ (forwardFrameSimplex X J g)).1,
    ⟨J, forwardFrameSimplex X J g, rfl⟩⟩

private theorem mayF4ForwardRigidSimplex :
    ((rigHomW (P X)).φ 1 J S).app d₁ (mayF4RigidSimplex X J g) =
      forwardFrameSimplex X J g := by
  let F := WS (P X) (mayGrade J) S
  let U := rigidK (P X) (mayGrade J) S
  let C := fwdRigidK (P X) (mayGrade J) S
  let e := mayF4RigidArrow X J g
  let f := F.morMap e
  let a := ContinuousMap.const (simplexParameter 1) (ComposableArrows.mk₁ (C := U.Obj)
    (⟨e, rfl, rfl⟩ : (U.src e : U.Obj) ⟶ (U.tgt e : U.Obj)))
  let b := ContinuousMap.const (simplexParameter 1) (ComposableArrows.mk₁ (C := C.Obj)
    (⟨f, rfl, rfl⟩ : (C.src f : C.Obj) ⟶ (C.tgt f : C.Obj)))
  apply (TopCat.toSSetObjEquivSet (C.internalNerve.obj d₁) d₁).injective
  change (F.nerveMap.app d₁).hom.comp
      (TopCat.toSSetObjEquivSet (U.internalNerve.obj d₁) d₁
        ((TopCat.toSSetObjEquivSet (U.internalNerve.obj d₁) d₁).symm a)) =
    TopCat.toSSetObjEquivSet (C.internalNerve.obj d₁) d₁
      ((TopCat.toSSetObjEquivSet (C.internalNerve.obj d₁) d₁).symm b)
  apply ContinuousMap.ext
  intro t
  change F.levelMap 1 (ComposableArrows.mk₁ _) = ComposableArrows.mk₁ _
  apply ComposableArrows.ext₁ (F.src_morMap e).symm (F.tgt_morMap e).symm
  apply ArrowCat.hom_ext
  exact (ArrowCat.eqToHom_comp_comp_eqToHom_val (F.src_morMap e).symm
    (⟨F.morMap e, rfl, rfl⟩ : (C.src (F.morMap e) : C.Obj) ⟶ (C.tgt (F.morMap e) : C.Obj))
    (F.tgt_morMap e)).symm

theorem mayF4EnrichedEmbed :
    ((mayEmbE (Q X) 1 J S).app d₁
      (((rigHomKE (selfEqProj X)).φ 1 J S).app d₁ (mayF4RigidSimplex X J g))).1 =
      mayUnaryConstantSimplex X (mayF4UnaryArrow X J g) := by
  rw [mayF4ProjectedRigidArrow_section]
  let C := mayUnaryCategory X
  let D := rigidK (Q X) (mayGrade J) S
  let e := mayF4ProjectedRigidArrow X J g
  let F := KSub.inclF (A := enrK (Q X) (mayGrade J)) (rigidObSet (Q X) (mayGrade J) S)
    (cg_of_homeo (rigidObHomeo (Q X) (mayGrade J) S))
    (cg_of_homeo (rigidMorHomeo₂ (Q X) (mayGrade J) S))
  apply (TopCat.toSSetObjEquivSet (C.internalNerve.obj d₁) d₁).injective
  apply ContinuousMap.ext
  intro t
  change ofEnrLevel (F.levelMap 1 (ComposableArrows.mk₁ (C := D.Obj)
    (⟨e, rfl, rfl⟩ : (D.src e : D.Obj) ⟶ (D.tgt e : D.Obj)))) =
      ComposableArrows.mk₁ (C := C.Obj)
        (⟨mayF4UnaryArrow X J g, rfl, rfl⟩ : (C.src (mayF4UnaryArrow X J g) : C.Obj) ⟶
          (C.tgt (mayF4UnaryArrow X J g) : C.Obj))
  apply ComposableArrows.ext₁ (by rfl) (by rfl)
  apply ArrowCat.hom_ext
  exact (ArrowCat.eqToHom_comp_comp_eqToHom_val _
    (⟨mayF4UnaryArrow X J g, rfl, rfl⟩ : (C.src (mayF4UnaryArrow X J g) : C.Obj) ⟶
      (C.tgt (mayF4UnaryArrow X J g) : C.Obj)) _).symm

theorem mayF4MarkedProjection :
    ap (forgetLabelPairs X) 1 d₁ (mayUnaryConstantSimplex X (mayF4UnaryArrow X J g)) =
      (((mayZeroSectionLabelIso X).hom.hom.app (FinPt.of 1)).app d₁).toFun
        (mayF4OriginalZeroSimplex X J g) := by
  let s := mayF4RigidSimplex X J g
  let rp := rigHomW (P X)
  let rq := rigHomW (Q X)
  let e := rigHomKE (selfEqProj X)
  let f := rigHomK (selfEqProj X)
  let x := ((mayEmbE (P X) 1 J S).app d₁ s).1
  have hW : ap rp.base.f 1 d₁ x =
      ((mayEmb (P X) 1 J S).app d₁ (forwardFrameSimplex X J g)).1 :=
    (embed_section_app rp 1 J S d₁ s).trans
      (congrArg (fun z ↦ ((mayEmb (P X) 1 J S).app d₁ z).1) (mayF4ForwardRigidSimplex X J g))
  have hE : ap e.base.f 1 d₁ x = mayUnaryConstantSimplex X (mayF4UnaryArrow X J g) :=
    (embed_section_app e 1 J S d₁ s).trans (mayF4EnrichedEmbed X J g)
  have hsq := congrArg (fun φ : RigSHom (mayRigSKE (P X)) (mayRigSK (Q X)) =>
    ap φ.base.f 1 d₁ x) (rigHomW_natural (selfEqProj X))
  change ap f.base.f 1 d₁ (ap rp.base.f 1 d₁ x) =
    ap rq.base.f 1 d₁ (ap e.base.f 1 d₁ x) at hsq
  rw [hW, hE] at hsq
  refine hsq.symm.trans ?_
  have hz := congrArg (fun ψ : (BGXX X).G.E ⟶ (BGX X).G.E =>
    ap ψ 1 d₁ (mayF4OriginalZeroSimplex X J g).1) (piX_eq_zeroProj X)
  refine hz.trans ?_
  change (((zeroIsoX X).hom.hom.app (FinPt.of 1)).app d₁).toFun
      ⟨(BGXX X).X.zeroProjVal 1 d₁ (mayF4OriginalZeroSimplex X J g).1, _⟩ = _
  exact congrArg (((zeroIsoX X).hom.hom.app (FinPt.of 1)).app d₁).toFun
    (Subtype.ext ((BGXX X).X.zeroProjVal_of_inZero 1 d₁ (mayF4OriginalZeroSimplex X J g).2))

end StableAdams.EvenPicardSpectrum.MayRectification
