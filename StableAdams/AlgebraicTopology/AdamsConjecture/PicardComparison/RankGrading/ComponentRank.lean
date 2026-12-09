module

public import StableAdams.AlgebraicTopology.GammaSpace.Permutative.ComponentRank
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.FundamentalGroup
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.StableLegs
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.VertexHalfRank
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.PicardGammaSpace
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition
open StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Pi1Gen
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev unary := FinPt.of 1
private abbrev d₀ := op ⦋0⦌
private abbrev X (p : ℕ) [Fact p.Prime] := singularLocalTwoSphere p

variable (p : ℕ) [Fact p.Prime]

/-- The actual augmentation identifies the component monoid of the roof with
the graded component monoid of the literal May source. -/
def originalMayAugmentationRankEquiv (special : (sphereMayOperatorBarGamma p).IsSpecial) :
    (lev (srcSp (sphereMayOperatorBarGamma p) special) 1).π₀ ≃* Multiplicative ℕ := by
  let f := pi0Can special (mayZeroSectionGamma_isSpecial (X p)) (mayOperatorBarAugmentation (X p))
  have hf : Function.Bijective f :=
    (mayOperatorBarAugmentation_levelWeak (X p) unary).bijective_mapπ₀
  exact (MulEquiv.ofBijective f hf).trans (mayZeroSectionGammaComponentRankEquiv (X p))

private theorem exists_pairGradeOne (X : SmashPow.PtSSet.{1}) :
    ∃ y : ((inversePairLabelMay X).level 1).obj d₀,
      ((mayGradedE (selfEqDiscreteFixedSmash X)).grade 1 d₀ y).1 1 = 1 := by
  let toLiteral := forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv
  let Y := inversePairLabelMay X
  let mapOne := PtSSet.toSSet.map (toLiteral.hom.app unary)
  have hmap : SSetW.IsWeakEquivalence mapOne := by
    change SSetW.IsWeakEquivalence
      (PtSSet.toSSet.map ((forgetLabelPairs X).hom.app unary) ≫
        PtSSet.toSSet.map ((mayZeroSectionLabelIso X).inv.hom.app unary))
    exact (forgetLabelPairs_levelWeak X unary).comp (SSetW.isWeakEquivalence_of_isIso _)
  obtain ⟨c, hc⟩ := (mayZeroSectionGammaComponentRank_bijective X).2 1
  obtain ⟨a, ha⟩ := hmap.bijective_mapπ₀.2 c
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective (X := Y.level 1) a
  have h : toLiteral ≫ mayZeroSectionGammaRankHom X = gradeHom (mayGradedE (selfEqDiscreteFixedSmash X)) := by
    unfold mayZeroSectionGammaRankHom
    change (forgetLabelPairs X ≫ (mayZeroSectionLabelIso X).inv) ≫
        (mayZeroSectionLabelIso X).hom ≫ gradeHom (BGX X).G = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact gradeHom_natural (gradedW (selfEqDiscreteFixedSmash X))
  have hy := congrArg (fun g : Y ⟶ natU =>
    ((((g.hom.app unary).app d₀).toFun y).1 1).down) h
  have value : mayZeroSectionGammaComponentRank X (SSet.mapπ₀ mapOne (SSet.π₀.mk y)) = 1 :=
    (congrArg (mayZeroSectionGammaComponentRank X) ha).trans hc
  exact ⟨y, hy.symm.trans value⟩

/-- A focused rank-one tuple has unary half-rank one in the actual right leg. -/
theorem sphereMayOperatorBarHalfRank_hits_one :
    ∃ a : ((sphereMayOperatorBarGamma p).level 1).π₀,
      GrouplikeOmegaSpectrum.hmEval RankGroup
        (SSet.mapπ₀ (PtSSet.toSSet.map
          ((sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)).hom.app unary)) a) =
        ULift.up (Multiplicative.ofAdd (1 : ℤ)) := by
  obtain ⟨y, hy⟩ := exists_pairGradeOne (X p)
  let s : (mayOperatorBar (X p)) _⦋0⦌ := ComposableArrows.mk₀
    (CategoryTheory.Functor.elementsMk _ (CoCart.pt 1) (y) : OpRec.El
      (OpRec.ofFunctor (rectifiedTotalDiagram (inversePairLabelMay (X p)))) 0)
  let x := nativeMayFocusedVertex p (q := 0) s (𝟙 unary)
  refine ⟨SSet.π₀.mk x, ?_⟩
  have value := nativeMayHalfRank_retainedVertex p (q := 0) s (𝟙 unary)
  dsimp only at value
  change GrouplikeOmegaSpectrum.hmEval RankGroup (SSet.π₀.mk
    (((sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)).hom.app unary).app d₀ x)) = _
  rw [value]
  have fibre :
      ((fibL (fun slot => (InvertibleComponents.baseMap.{1} (𝟙 unary)).down.1
          ((mayOperatorBarTuple (X p) (q := 0) s).π slot)) (0 : Fin 1).succ).map
        (nativeTupleRank (X p) (q := 0) s)).sum = 1 := by
    change ((fibL (fun i : Fin 1 => (𝟙 unary : unary ⟶ unary).toFun i.succ) (0 : Fin 1).succ).map
      (fun i => (mayOperatorBarGrade (X p) (q := 0) s).1 i.succ)).sum = 1
    let I : MonoidGamma.Vec ℕ unary := mayOperatorBarGrade (X p) (q := 0) s
    exact (orderedFiberRanks_sum (𝟙 unary) I (0 : Fin 1)).trans
      ((congrArg (fun g : MonoidGamma.Vec ℕ unary => g.1 1)
        (MonoidGamma.push_id I)).trans hy)
  exact congrArg (fun n : ℕ => ULift.up (Multiplicative.ofAdd (n : ℤ))) fibre

private abbrev rankSpecial := GrouplikeOmegaSpectrum.hm_isSpecial RankGroup

private def integerRankEquiv :
    (lev (srcSp rankGammaTarget rankSpecial) 1).π₀ ≃* Multiplicative ℤ := by
  have h : Function.Bijective (GrouplikeOmegaSpectrum.hmEval RankGroup) :=
    Additive.toMul.bijective.comp (MonoidGamma.evalOne_bijective (Additive RankGroup))
  exact (MulEquiv.ofBijective (GrouplikeOmegaSpectrum.hmEval RankGroup) h).trans MulEquiv.ulift

private def intCastRank : Multiplicative ℕ →* Multiplicative ℤ where
  toFun n := Multiplicative.ofAdd (Int.ofNat (Multiplicative.toAdd n))
  map_one' := rfl
  map_mul' _ _ := congrArg Multiplicative.ofAdd (Int.natCast_add _ _)

private theorem eq_intCastRank_of_hits_one (f : Multiplicative ℕ →* Multiplicative ℤ)
    (hits : ∃ n, f n = Multiplicative.ofAdd 1) : f = intCastRank := by
  obtain ⟨n, hn⟩ := hits
  let a : Multiplicative ℕ := Multiplicative.ofAdd 1
  have pow : n = a ^ Multiplicative.toAdd n := by
    simp [a, ← ofAdd_nsmul]
  have hmul : ((Multiplicative.toAdd n : ℕ) : ℤ) * Multiplicative.toAdd (f a) = 1 := by
    have he := congrArg (@Multiplicative.toAdd ℤ) (((congrArg f pow).trans (map_pow f _ _)).symm.trans hn)
    change Multiplicative.toAdd ((Multiplicative.ofAdd (Multiplicative.toAdd (f a))) ^
      Multiplicative.toAdd n) = 1 at he
    simpa only [← ofAdd_nsmul, nsmul_eq_mul, toAdd_ofAdd] using he
  apply MonoidHom.ext_mnat
  apply Multiplicative.toAdd.injective
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hmul with h | h
  · exact h.2
  · omega

/-- In the augmentation coordinate, the actual unary half-rank is `ℕ → ℤ`. -/
theorem sphereMayOperatorBarHalfRank_component_triangle
    (special : (sphereMayOperatorBarGamma p).IsSpecial)
    (a : (lev (srcSp (sphereMayOperatorBarGamma p) special) 1).π₀) :
    Multiplicative.toAdd (integerRankEquiv
      (pi0Can special rankSpecial (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)) a)) =
        Int.ofNat (Multiplicative.toAdd (originalMayAugmentationRankEquiv p special a)) := by
  let e := originalMayAugmentationRankEquiv p special
  let f := integerRankEquiv.toMonoidHom.comp
    (pi0Can special rankSpecial (sphereMayOperatorBarHalfRank p (originalMayStrictLaws p)))
  have h := eq_intCastRank_of_hits_one (f.comp e.symm.toMonoidHom) (by
    obtain ⟨v, hv⟩ := sphereMayOperatorBarHalfRank_hits_one p
    let w : (lev (srcSp (sphereMayOperatorBarGamma p) special) 1).π₀ := v
    refine ⟨e w, ?_⟩
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    exact congrArg ULift.down hv)
  have ha := DFunLike.congr_fun h (e a)
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at ha
  exact congrArg (@Multiplicative.toAdd ℤ) ha

end StableAdams.EvenPicardSpectrum.MayRectification
