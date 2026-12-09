module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SymmetricSequence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MonoidAxiom.DayProductLevelEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.LiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Limits MorphismProperty Simplicial

namespace StableAdams.DayProductLevelMono

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SymmetricMonoidalLocalization.StableMonoid

theorem discrete_colim_mono {S : Type} {F G : Discrete S ⥤ PointedSSet.{0}}
    (α : F ⟶ G) (hα : ∀ s, Mono (α.app s).right)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG) :
    Mono (hF.map cG α).right := by
  have h : (ptLift SSet.modelCategoryQuillen.I.rlp).llp (hF.map cG α) := by
    apply MorphismProperty.IsStableUnderColimitsOfShape.condition F G cF cG hF hG α
    · intro s
      rw [llp_ptLift_iff, KanQuillen.llp_rlp_I]
      exact hα s
    · intro s
      exact IsColimit.ι_map hF cG α s
  rwa [llp_ptLift_iff, KanQuillen.llp_rlp_I] at h

theorem thin_colim_mono {C : Type} [SmallCategory C] [Quiver.IsThin C]
    (hiso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f)
    {F G : C ⥤ PointedSSet.{0}} (α : F ⟶ G)
    (hα : ∀ c, Mono (α.app c).right)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG) :
    Mono (hF.map cG α).right := by
  have := repFunctor_full hiso
  have := repFunctor_faithful (C := C)
  have := repFunctor_essSurj (C := C)
  have : (repFunctor C).IsEquivalence := {}
  let ι := repFunctor C
  let hF' := (Functor.Final.isColimitWhiskerEquiv ι cF).symm hF
  let hG' := (Functor.Final.isColimitWhiskerEquiv ι cG).symm hG
  have e : hF.map cG α = hF'.map (cG.whisker ι) (Functor.whiskerLeft ι α) := by
    refine hF'.hom_ext fun s => ?_
    rw [IsColimit.ι_map]
    exact IsColimit.ι_map hF cG α (ι.obj s)
  rw [e]
  exact discrete_colim_mono _ (fun s => hα _) hF' hG'

theorem smash_mono {B B' : PointedSSet.{0}} (v : B ⟶ B') (hv : Mono v.right)
    (K : PointedSSet.{0}) : Mono (v ▷ K).right := by
  have hmono : Mono (ptPP v (fromPt K)).right := (ptPP_mono_weak v (fromPt K) hv (mono_fromPt_right K)).1
  rw [← inr_ptPP_fromPt v K]
  change Mono ((pushout.inr (v ▷ ptInit) (B ◁ fromPt K)).right ≫
    (ptPP v (fromPt K)).right)
  have hiso : IsIso (pushout.inr (v ▷ ptInit) (B ◁ fromPt K)).right :=
    (CategoryTheory.Under.forget _).map_isIso _
  exact mono_comp' (by infer_instance) hmono

theorem dayWhiskerRight_mono {X Y : SymmetricSequence.{0}} (f : X ⟶ Y)
    (hf : ∀ x : FiniteBijection, Mono (f.natTrans.app x).right)
    (G : SymmetricSequence.{0}) (x : FiniteBijection) :
    Mono ((f ▷ G).natTrans.app x).right := by
  obtain ⟨m⟩ := x
  rw [day_whiskerRight_eq_map]
  exact thin_colim_mono (costructuredArrow_tensor_isIso _) _
    (fun c => smash_mono _ (hf _) _) (dayConeAtIsColimit X G m) (dayConeAtIsColimit Y G m)

end StableAdams.DayProductLevelMono
