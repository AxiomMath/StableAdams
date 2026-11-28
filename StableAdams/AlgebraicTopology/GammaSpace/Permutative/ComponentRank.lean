module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.Zigzag.RectifiedTotal
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseReplacement
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ChosenPointReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the literal May source

At arity one the zero section of the May construction has one object for each
smash power. Its actual singleton grading identifies those components with
the free additive monoid on the rank-one object.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar
  StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
  StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma

namespace StableAdams.EvenPicardSpectrum

private abbrev D (X : SmashPow.PtSSet.{1}) := selfEqDiscreteFixedSmash X

private abbrev vertexObject (C : KArrowCat.{1}) (x : C.singNerve.obj (op ⦋0⦌)) :
    C.Ob := (gsxAt x (Classical.arbitrary _)).obj 0

private theorem eq_singBase_vertex (C : KArrowCat.{1})
    (x : C.singNerve.obj (op ⦋0⦌)) :
    x = C.singBase (vertexObject C x) (op ⦋0⦌) := by
  apply (TopCat.toSSetObjEquivSet (C.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).injective
  refine ContinuousMap.ext fun w => ?_
  rw [KArrowCat.singBase, TopCat.toSSetObjEquivSet_apply_eq, Equiv.apply_symm_apply]
  change (gsxAt x w : C.Level 0) = C.constString (vertexObject C x) 0
  rw [Subsingleton.elim w (Classical.arbitrary _)]
  exact ComposableArrows.ext₀ rfl

private theorem vertexObject_base (C : KArrowCat.{1}) (a : C.Ob) :
    vertexObject C (C.singBase a (op ⦋0⦌)) = a := by
  change ((TopCat.toSSetObjEquivSet _ _)
    ((TopCat.toSSetObjEquiv (C.internalNerve.obj (op ⦋0⦌)) (op ⦋0⦌)).symm
      (ContinuousMap.const _ (C.constString a 0))) (Classical.arbitrary _)).obj 0 = a
  rw [TopCat.toSSetObjEquivSet_apply_eq, Equiv.apply_symm_apply]
  rfl

/-- The literal May Γ-space graded by its discrete singleton smash powers. -/
def mayZeroSectionGammaRankHom (X : SmashPow.PtSSet.{1}) : mayZeroSectionGamma X ⟶ natU :=
  (mayZeroSectionLabelIso X).hom ≫ gradeHom (BGX X).G

private abbrev mayOne (X : SmashPow.PtSSet.{1}) := mayCatAt (D X) 1

private abbrev labelOneRank (X : SmashPow.PtSSet.{1})
    (x : (mayOne X).singNerve.obj (op ⦋0⦌)) : ℕ :=
  simplexRank (D X) (n := 1) x oneS

private theorem labelOneRank_eq (X : SmashPow.PtSSet.{1})
    (x : (mayOne X).singNerve.obj (op ⦋0⦌)) :
    labelOneRank X x =
      (D X).grade ((epsOne (D X).toKPermCat).obMap (vertexObject (mayOne X) x)) := rfl

private theorem labelOneRank_bijective (X : SmashPow.PtSSet.{1}) :
    Function.Bijective (labelOneRank X) := by
  let P := (D X).toKPermCat
  constructor
  · intro x y h
    rw [labelOneRank_eq, labelOneRank_eq] at h
    have hOb : (epsOne P).obMap (vertexObject (mayOne X) x) =
        (epsOne P).obMap (vertexObject (mayOne X) y) := by
      apply (D X).obEquiv.injective
      have hPUnit : ∀ a b : Σ _ : ℕ, PUnit.{2}, a.1 = b.1 → a = b := by
        rintro ⟨i, a⟩ ⟨j, b⟩ rfl
        cases a
        cases b
        rfl
      exact hPUnit _ _ h
    have hObj : Function.Injective (epsOne P).obMap := by
      intro a b hab
      have hInv : ∀ c, (sigOne P).obMap ((epsOne P).obMap c) = c :=
        fun c => congrArg (fun f => f.obMap c) (sigOne_epsOne (P := P))
      exact (hInv a).symm.trans ((congrArg (sigOne P).obMap hab).trans (hInv b))
    exact (eq_singBase_vertex _ x).trans
      ((congrArg (fun a => (mayOne X).singBase a (op ⦋0⦌)) (hObj hOb)).trans
        (eq_singBase_vertex _ y).symm)
  · intro n
    let a : P.Ob := (D X).obEquiv.symm ⟨n, PUnit.unit⟩
    refine ⟨(mayOne X).singBase ((sigOne P).obMap a) (op ⦋0⦌), ?_⟩
    rw [labelOneRank_eq, vertexObject_base]
    have h : (epsOne P).obMap ((sigOne P).obMap a) = a :=
      congrArg (fun f => f.obMap a) (epsOne_sigOne (P := P))
    rw [h]
    exact congrArg Sigma.fst ((D X).obEquiv.apply_symm_apply ⟨n, PUnit.unit⟩)

/-- The component rank of the literal source, read by the actual Γ-map. -/
def mayZeroSectionGammaComponentRank (X : SmashPow.PtSSet.{1}) : ((mayZeroSectionGamma X).level 1).π₀ → ℕ :=
  fun a => (MonoidGamma.evalOne (ULift.{1} ℕ)
    (SSet.mapπ₀ (PtSSet.toSSet.map ((mayZeroSectionGammaRankHom X).hom.app (FinPt.of 1))) a)).down

private abbrev labelVertex (X : SmashPow.PtSSet.{1}) :=
  (PtSSet.toSSet.map ((mayZeroSectionLabelIso X).hom.hom.app (FinPt.of 1))).app (op ⦋0⦌)

theorem mayZeroSectionGammaComponentRank_mk (X : SmashPow.PtSSet.{1})
    (x : ((mayZeroSectionGamma X).level 1).obj (op ⦋0⦌)) :
    mayZeroSectionGammaComponentRank X (SSet.π₀.mk x) =
      simplexRank (D X) (n := 1) (labelVertex X x) oneS := by
  change ((((gradeHom (BGX X).G).hom.app (FinPt.of 1)).app (op ⦋0⦌)
    (labelVertex X x)).1 1).down = _
  exact extGrade_coe (simplexRank (D X) (n := 1) (labelVertex X x)) oneS

/-- The component rank of the vertex represented by an object is its literal grade. -/
theorem mayZeroSectionGammaComponentRank_object (X : SmashPow.PtSSet.{1})
    (x : ((mayZeroSectionGamma X).level 1).obj (op ⦋0⦌)) (a : (D X).toKPermCat.Ob)
    (h : labelVertex X x = (mayOne X).singBase ((sigOne (D X).toKPermCat).obMap a) (op ⦋0⦌)) :
    mayZeroSectionGammaComponentRank X (SSet.π₀.mk x) = (D X).grade a := by
  rw [mayZeroSectionGammaComponentRank_mk, h]
  change labelOneRank X ((mayOne X).singBase ((sigOne (D X).toKPermCat).obMap a) (op ⦋0⦌)) = _
  rw [labelOneRank_eq, vertexObject_base]
  exact congrArg ((D X).grade)
    (congrArg (fun f => f.obMap a) (epsOne_sigOne (P := (D X).toKPermCat)))

theorem mayZeroSectionGammaVertexComponent_injective (X : SmashPow.PtSSet.{1}) :
    Function.Injective (SSet.π₀.mk (X := (mayZeroSectionGamma X).level 1)) := by
  intro x y h
  have hIso : Function.Bijective (labelVertex X) := by
    apply (isIso_iff_bijective _).1
    infer_instance
  exact hIso.1 ((labelOneRank_bijective X).1
    ((mayZeroSectionGammaComponentRank_mk X x).symm.trans
      ((congrArg (mayZeroSectionGammaComponentRank X) h).trans (mayZeroSectionGammaComponentRank_mk X y))))

theorem mayZeroSectionGammaComponentRank_bijective (X : SmashPow.PtSSet.{1}) :
    Function.Bijective (mayZeroSectionGammaComponentRank X) := by
  have hIso : Function.Bijective (labelVertex X) := by
    apply (isIso_iff_bijective _).1
    infer_instance
  constructor
  · intro a b h
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (hIso.1 ((labelOneRank_bijective X).1
      ((mayZeroSectionGammaComponentRank_mk X x).symm.trans
        (h.trans (mayZeroSectionGammaComponentRank_mk X y)))))
  · intro n
    obtain ⟨y, hy⟩ := (labelOneRank_bijective X).2 n
    obtain ⟨x, rfl⟩ := hIso.2 y
    exact ⟨SSet.π₀.mk x, (mayZeroSectionGammaComponentRank_mk X x).trans hy⟩

theorem mayZeroSectionGamma_isSpecial (X : SmashPow.PtSSet.{1}) : (mayZeroSectionGamma X).IsSpecial :=
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.ChosenPoint.isSpecial_of_iso (mayZeroSectionLabelIso X).symm
    (mayRigSObjK_special (D X))

private abbrev mayZeroSectionGammaSpecial (X : SmashPow.PtSSet.{1}) : SpecialGamma.{1} :=
  srcSp (mayZeroSectionGamma X) (mayZeroSectionGamma_isSpecial X)

private theorem mayZeroSectionGammaComponentRank_mul (X : SmashPow.PtSSet.{1})
    (a b : (lev (mayZeroSectionGammaSpecial X) 1).π₀) :
    mayZeroSectionGammaComponentRank X (pMul (mayZeroSectionGammaSpecial X) a b) =
      mayZeroSectionGammaComponentRank X a + mayZeroSectionGammaComponentRank X b := by
  let A := mayZeroSectionGammaSpecial X
  obtain ⟨c, hc⟩ := (segπ₀ A).surjective (a, b)
  induction c using SSet.π₀.rec with | mk x => ?_
  rw [pMul_spec A hc]
  rw [segπ₀_mk] at hc
  have ha : SSet.π₀.mk (A.obj.act (FinPt.proj 2 0) (op ⦋0⦌) x) = a :=
    congrArg Prod.fst hc
  have hb : SSet.π₀.mk (A.obj.act (FinPt.proj 2 1) (op ⦋0⦌) x) = b :=
    congrArg Prod.snd hc
  rw [← ha, ← hb]
  let f := mayZeroSectionGammaRankHom X
  let y : MonoidGamma.Vec (ULift.{1} ℕ) (FinPt.of 2) :=
    ((f.hom.app (FinPt.of 2)).app (op ⦋0⦌)).toFun x
  have rankAct (d : FinPt.of 2 ⟶ FinPt.of 1) :
      mayZeroSectionGammaComponentRank X (SSet.π₀.mk ((mayZeroSectionGamma X).act d (op ⦋0⦌) x)) =
        ((MonoidGamma.push d y).1 1).down :=
    congrArg (fun z : MonoidGamma.Vec (ULift.{1} ℕ) (FinPt.of 1) => (z.1 1).down)
      (congrArg (fun f => (f.app (op ⦋0⦌)).toFun x) (f.hom.naturality d))
  change mayZeroSectionGammaComponentRank X
      (SSet.π₀.mk ((mayZeroSectionGamma X).act (FinPt.fold 2) (op ⦋0⦌) x)) =
    mayZeroSectionGammaComponentRank X (SSet.π₀.mk ((mayZeroSectionGamma X).act (FinPt.proj 2 0) (op ⦋0⦌) x)) +
    mayZeroSectionGammaComponentRank X (SSet.π₀.mk ((mayZeroSectionGamma X).act (FinPt.proj 2 1) (op ⦋0⦌) x))
  rw [rankAct, rankAct, rankAct, MonoidGamma.push_fold_two,
    MonoidGamma.push_proj_one, MonoidGamma.push_proj_one]
  rfl

/-- Canonical component monoid of the literal May source, in the coordinate used by
group-completion recognition. -/
def mayZeroSectionGammaComponentRankEquiv (X : SmashPow.PtSSet.{1}) :
    (lev (srcSp (mayZeroSectionGamma X) (mayZeroSectionGamma_isSpecial X)) 1).π₀ ≃* Multiplicative ℕ where
  toEquiv := (Equiv.ofBijective (mayZeroSectionGammaComponentRank X)
    (mayZeroSectionGammaComponentRank_bijective X)).trans Multiplicative.ofAdd
  map_mul' := fun a b => congrArg Multiplicative.ofAdd (mayZeroSectionGammaComponentRank_mul X a b)

end StableAdams.EvenPicardSpectrum
