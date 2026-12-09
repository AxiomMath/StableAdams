module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.Smallness
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.SectionedFibrationClassification.SmashPow StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet (toSSet)
open StableAdams.ConnectiveComplexKTheory.ContData (RV)

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

def simplexShrink (U : SimplexCategoryᵒᵖ) : (X.obj U).X ≃ Shrink.{0} ((toSSet.obj X).obj U) :=
  equivShrink ((toSSet.obj X).obj U)

def smallPointed : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{0} where
  obj U := ⟨(shrinkSSet (toSSet.obj X)).obj U, simplexShrink X U (pt X U)⟩
  map {U V} θ := ⟨(shrinkSSet (toSSet.obj X)).map θ, by
    change simplexShrink X V (act X θ ((simplexShrink X U).symm (simplexShrink X U (pt X U)))) =
      simplexShrink X V (pt X V)
    rw [Equiv.symm_apply_apply, act_pt]⟩
  map_id U := Pointed.Hom.ext (funext fun x ↦
    ConcreteCategory.congr_hom ((shrinkSSet (toSSet.obj X)).map_id U) x)
  map_comp f g := Pointed.Hom.ext (funext fun x ↦
    ConcreteCategory.congr_hom ((shrinkSSet (toSSet.obj X)).map_comp f g) x)

theorem smallPointed_act {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (X.obj U).X) :
    act (smallPointed X) θ (simplexShrink X U x) = simplexShrink X V (act X θ x) := by
  change simplexShrink X V (act X θ ((simplexShrink X U).symm (simplexShrink X U x))) = _
  rw [Equiv.symm_apply_apply]

def smallSlots (n : ℕ) : FinU.{u} n ≃ FinU.{0} n := Equiv.ulift.trans Equiv.ulift.symm

def smallTuple (n : ℕ) (U : SimplexCategoryᵒᵖ) :
    Tup X (FinU.{u} n) U ≃ Tup (smallPointed X) (FinU.{0} n) U :=
  (Equiv.arrowCongr (smallSlots n) (simplexShrink X U)).subtypeEquiv (fun x ↦ by
    constructor
    · intro hx b hb
      exact hx ((smallSlots n).symm b) ((simplexShrink X U).injective hb)
    · intro hx a ha
      apply hx (smallSlots n a)
      change simplexShrink X U (x ((smallSlots n).symm (smallSlots n a))) =
        simplexShrink X U (pt X U)
      rw [Equiv.symm_apply_apply, ha])

private theorem smallPower_tupMap (n : ℕ) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (x : Option (Tup X (FinU.{u} n) U)) :
    Equiv.optionCongr (smallTuple X n V) (tupMap X (FinU.{u} n) θ x) =
      tupMap (smallPointed X) (FinU.{0} n) θ (Equiv.optionCongr (smallTuple X n U) x) := by
  cases x with
  | none => rfl
  | some x =>
    have h (b : FinU.{0} n) :
        act (smallPointed X) θ ((smallTuple X n U x).val b) =
          simplexShrink X V (act X θ (x.val ((smallSlots n).symm b))) :=
      smallPointed_act X θ _
    have hiff : (∀ a, act X θ (x.val a) ≠ pt X V) ↔
        ∀ b, act (smallPointed X) θ ((smallTuple X n U x).val b) ≠ pt (smallPointed X) V := by
      constructor
      · intro ha b hb
        rw [h b] at hb
        exact ha _ ((simplexShrink X V).injective hb)
      · intro hb a ha
        apply hb (smallSlots n a)
        rw [h, Equiv.symm_apply_apply, ha]
        rfl
    change Equiv.optionCongr (smallTuple X n V) (tupMap X _ θ (some x)) =
      tupMap (smallPointed X) _ θ (some (smallTuple X n U x))
    by_cases hx : ∀ a, act X θ (x.val a) ≠ pt X V
    · rw [tupMap_some_of X θ x hx, tupMap_some_of (smallPointed X) θ _ (hiff.1 hx)]
      exact congrArg some (Subtype.ext (funext fun b ↦ (h b).symm))
    · rw [tupMap_some_of_not X θ x hx, tupMap_some_of_not (smallPointed X) θ _ (hiff.not.mp hx)]
      rfl

def smallPowerTensorIso (n : ℕ) :
    toSSet.obj (FX X (n + 1)) ≅ SSet.uliftFunctor.{u, 0}.obj (toSSet.obj (FX (smallPointed X) (n + 1))) :=
  NatIso.ofComponents
    (fun U ↦ ((Equiv.optionCongr (smallTuple X (n + 1) U)).trans Equiv.ulift.symm).toIso)
    (fun {_ _} θ ↦ by
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg ULift.up (smallPower_tupMap X (n + 1) θ x))

def smallPowerTensorHomeo (n : ℕ) : RV X (n + 1) ≃ₜ RV (smallPointed X) (n + 1) :=
  (TopCat.homeoOfIso (SSet.toTop.{u}.mapIso (smallPowerTensorIso X n))).trans
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.realULiftHomeo.{u, 0} (toSSet.obj (FX (smallPointed X) (n + 1))))

end StableAdams.EvenPicardSpectrum.MayRectification
