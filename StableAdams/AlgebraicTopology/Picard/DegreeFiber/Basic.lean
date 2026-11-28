module

public import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.PicardDegreeFiber
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Constant
import StableAdams.AlgebraicTopology.Picard.Even.PiZero
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseFibrant
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.Picard.Even.RankPullback.Components
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite TypeCat
open StableAdams.GammaSpaceHomotopyTheory StableAdams.PicardGammaSpace StableAdams.SectionedFibrationClassification.BFGamma StableAdams.ArithmeticFractureSquare.RigidReedyU

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime]

private abbrev one := FinPt.of 1
private abbrev invertibleCore := InvertibleFiberCore.invertibleCore (presentation p) (monoidalPresentation p)
private abbrev normalizedUnary := (evalU one).obj (picardGamma p)

/-- The actual localized Picard core maps to the normalized singleton
through the existing unary core and comma inclusions. -/
def originalPicardCoreToUnary : invertibleCore p ⟶ normalizedUnary p :=
  (InvertibleFiberCore.unitFibreIso (presentation p) (monoidalPresentation p)).inv ≫
    PicardSpecial.fibreIncl (picardCoreProjection p) 1 ≫
    (GammaNormalize.quotientMap (PicardGamma.diagram (picardCoreProjection p))).app one

omit [Fact p.Prime] in
theorem originalPicardCoreToUnary_weak : SSetW.IsWeakEquivalence (originalPicardCoreToUnary p) := by
  have props := InvertiblePresentation.properties (presentation p) (monoidalPresentation p)
  exact (SSetW.isWeakEquivalence_of_isIso
    (InvertibleFiberCore.unitFibreIso (presentation p) (monoidalPresentation p)).inv).comp
      ((PicardSpecial.fibreIncl_weak (picardCoreProjection p) props.1 1).comp
        (PicardGamma.quotient_weak (picardCoreProjection p) props.1 props.2 one))

private def degreeMap : normalizedUnary p ⟶ constantSSet (ULift.{1} ℤ) where
  app K := ↾fun x => ULift.up (ambientPicardUnaryDegree p K x)
  naturality {K L} f := by
    ext x
    exact congrArg ULift.up (ambientPicardUnaryDegree_map p f x)

private def degreeMark (d : ℤ) :
    constantSSet (PUnit.{2}) ⟶ constantSSet (ULift.{1} ℤ) :=
  (Functor.const SimplexCategoryᵒᵖ).map (↾fun _ => ULift.up d)

private def toPoint (d : ℤ) : ambientPicardUnaryDegreeFiber p d ⟶ constantSSet (PUnit.{2}) where
  app _ := ↾fun _ => PUnit.unit

private theorem ambientDegreeFiber_isPullback (d : ℤ) :
    IsPullback (ambientPicardUnaryDegreeFiberInclusion p d) (toPoint p d) (degreeMap p) (degreeMark d) := by
  have comm : ambientPicardUnaryDegreeFiberInclusion p d ≫ degreeMap p = toPoint p d ≫ degreeMark d := by
    ext K x
    exact congrArg ULift.up x.property
  refine ⟨⟨comm⟩, ⟨evaluationJointlyReflectsLimits _ fun K => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ comm).2 ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun m => m.app K) comm, ?_, ?_⟩ |>.isLimit
  · rintro x y ⟨equal, _⟩
    exact Subtype.ext equal
  · intro x y equal
    cases y
    refine ⟨⟨x, ?_⟩, rfl, rfl⟩
    exact congrArg ULift.down equal

theorem ambientPicardUnaryDegreeFiberInclusion_fibration (d : ℤ) :
    Fibration (ambientPicardUnaryDegreeFiberInclusion p d) := by
  have disc (A : Type 1) : IsDisc (constantSSet A) :=
    fun _ => inferInstanceAs (IsIso (𝟙 _))
  have f := (SSet.modelCategoryQuillen.fibration_iff (degreeMark d)).2
    (rlp_of_isDisc (disc _) (disc _) _)
  exact (fibration_iff _).2 ((fibrations SSet.{1}).of_isPullback
    (ambientDegreeFiber_isPullback p d).flip (mem_fibrations (degreeMark d)))

private def readIntegralRank (v : RankVec one) : ULift.{1} ℤ :=
  ⟨Multiplicative.toAdd (Additive.toMul (v.1 1)).down⟩

private theorem readIntegralRank_bijective : Function.Bijective readIntegralRank := by
  constructor
  · intro v w equal
    apply MonoidGamma.vec_one_ext
    exact congrArg (fun d : ULift.{1} ℤ =>
      Additive.ofMul (ULift.up (Multiplicative.ofAdd d.down))) equal
  · intro d
    refine ⟨MonoidGamma.single (Additive.ofMul (ULift.up (Multiplicative.ofAdd d.down))), ?_⟩
    apply ULift.ext
    unfold readIntegralRank
    rw [MonoidGamma.single_one]
    rfl

private theorem degreeMap_components_bijective : Function.Bijective (SSet.mapπ₀ (degreeMap p)) := by
  let e : RankVec one ≅ ULift.{1} ℤ := (Equiv.ofBijective _ readIntegralRank_bijective).toIso
  let r := ((Functor.const SimplexCategoryᵒᵖ).mapIso e).hom
  let rank := (evalU one).map (rankGamma p)
  have eq : degreeMap p = rank ≫ r := by
    ext K x
    rfl
  have mapEq : SSet.mapπ₀ (degreeMap p) = SSet.mapπ₀ r ∘ SSet.mapπ₀ rank := by
    funext x
    exact (congrArg (fun h => SSet.mapπ₀ h x) eq).trans (SSet.mapπ₀_comp_apply rank r x)
  exact (congrArg Function.Bijective mapEq).mpr
    ((SSetW.isWeakEquivalence_of_isIso r).bijective_mapπ₀.comp (rankGamma_components_bijective p))

private theorem connected_of_bijective_components {X Y : SSet.{1}} {f : X ⟶ Y}
    (components : Function.Bijective (SSet.mapπ₀ f)) (h : Y.IsConnected) :
    X.IsConnected := by
  let := h
  refine (SSet.isConnected_iff X).2 ⟨components.injective.subsingleton, ?_⟩
  obtain ⟨x, _⟩ := components.surjective (Classical.arbitrary Y.π₀)
  exact (SSet.π₀.nonempty_iff X).mp ⟨x⟩

theorem ambientPicardUnaryDegreeFiber_connected (d : ℤ) :
    (ambientPicardUnaryDegreeFiber p d).IsConnected := by
  have h : (constantSSet (PUnit.{2})).IsConnected := by
    refine (SSet.isConnected_iff _).2 ⟨⟨fun x y => ?_⟩, ?_⟩
    · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
      obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
      exact congrArg SSet.π₀.mk (Subsingleton.elim (α := PUnit.{2}) x y)
    · exact (SSet.π₀.nonempty_iff _).mp ⟨SSet.π₀.mk PUnit.unit⟩
  exact connected_of_bijective_components
    (pullback_components_of_discrete (fun _ => ULift.up d)
      (ambientDegreeFiber_isPullback p d) (degreeMap_components_bijective p))
    h

/-- The strict degree fibre of the original localized Picard core over the
same normalized degree map. -/
abbrev originalPicardCoreDegreeFiber (d : ℤ) : SSet.{1} :=
  pullback (originalPicardCoreToUnary p) (ambientPicardUnaryDegreeFiberInclusion p d)

abbrev originalPicardCoreDegreeFiberInclusion (d : ℤ) :
    originalPicardCoreDegreeFiber p d ⟶ invertibleCore p := pullback.fst _ _

abbrev originalPicardCoreDegreeFiberToAmbient (d : ℤ) :
    originalPicardCoreDegreeFiber p d ⟶ ambientPicardUnaryDegreeFiber p d := pullback.snd _ _

theorem originalPicardCoreDegreeFiberToAmbient_weak (d : ℤ) :
    SSetW.IsWeakEquivalence (originalPicardCoreDegreeFiberToAmbient p d) := by
  have := ambientPicardUnaryDegreeFiberInclusion_fibration p d
  exact PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback
    (originalPicardCoreToUnary p) (ambientPicardUnaryDegreeFiberInclusion p d))
    (originalPicardCoreToUnary_weak p)

theorem originalPicardCoreDegreeFiber_kan (d : ℤ) :
    SSet.KanComplex (originalPicardCoreDegreeFiber p d) := by
  have := ambientPicardUnaryDegreeFiberInclusion_fibration p d
  have incl : Fibration (originalPicardCoreDegreeFiberInclusion p d) :=
    PuncturedCellRetraction.fibration_pullback_fst _ _
  have coreKan := InvertibleFiberCore.invertibleCore_kan (presentation p) (monoidalPresentation p)
  rw [SSet.KanComplex, isFibrant_iff]
  have terminalEq : terminal.from (originalPicardCoreDegreeFiber p d) =
      originalPicardCoreDegreeFiberInclusion p d ≫ terminal.from (invertibleCore p) :=
    terminal.hom_ext _ _
  rw [terminalEq]
  exact (fibration_iff _).2 ((fibrations SSet.{1}).comp_mem _ _
    (mem_fibrations _) ((fibration_iff _).1 ((isFibrant_iff _).1 coreKan)))

theorem originalPicardCoreDegreeFiber_connected (d : ℤ) :
    (originalPicardCoreDegreeFiber p d).IsConnected :=
  connected_of_bijective_components (originalPicardCoreDegreeFiberToAmbient_weak p d).bijective_mapπ₀
    (ambientPicardUnaryDegreeFiber_connected p d)

end StableAdams.EvenPicardSpectrum.MayRectification
