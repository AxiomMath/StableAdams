module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.PushoutPullbackPasting
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Detection
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp homotopy-cartesian spans glue along a mono leg

A strict map of spans
`X₁ ←f− X₀ −i→ X₂` to `Y₁ ←g− Y₀ −k→ Y₂` (with `i`, `k` mono, `f`, `g` arbitrary),
with `p₀, p₁, p₂` sharp (`StrictSequentialSpectrumModel.IsSharp`) and both transition squares homotopy cartesian
(`ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact`, the vertical map being the fibrantly replaced leg),
induces a sharp map `q : X₁₂ ⟶ Y₁₂` of (arbitrary) pushouts and each of the three
object-to-pushout squares is homotopy cartesian (`simplicial_sharp_mono_span_gluing`).

The proof has three steps:
* `gluing_strict`: both transition squares strict pullbacks (van Kampen for the mono pushout of
  the base, then sharpness by lifting each simplex of `Y₁₂` to `Y₁` or `Y₂`);
* `gluing_rightStrict`: only the right transition a strict pullback (replace `X₀` by
  `U = Y₀ ×_{Y₁} X₁`, weak pushout extension, mono pushout–pullback pasting);
* `simplicial_sharp_mono_span_gluing`: general case (replace `X₀` by `U = Y₀ ×_{Y₂} X₂`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents

attribute [local instance] KanQuillen.modelCategory

/-! ### Generic helpers -/

/-- A strict pullback square against a sharp map is homotopy cartesian (any commutativity
witness). -/
lemma hc_of_isPullback {P A X B : SSet.{u}} {a : A ⟶ B} {p : X ⟶ B} {pa : P ⟶ A}
    {pb : P ⟶ X} (h : IsPullback pb pa p a) (hp : IsSharp p) (w : pa ≫ a = pb ≫ p) :
    IsHomotopyCartesian sSetFact a p pa pb w :=
  isHomotopyCartesian_of_isPullback_of_isSharp h hp

/-- Homotopy-cartesianness is unchanged by precomposing the corner with a weak map. -/
lemma hc_of_corner {P P' A X B : SSet.{u}} {a : A ⟶ B} {p : X ⟶ B} {pa : P ⟶ A}
    {pb : P ⟶ X} {pa' : P' ⟶ A} {pb' : P' ⟶ X} (w : pa ≫ a = pb ≫ p)
    (w' : pa' ≫ a = pb' ≫ p) (c : P ⟶ P') (hca : c ≫ pa' = pa) (hcb : c ≫ pb' = pb)
    (hc : weakEquivalences SSet.{u} c) (h' : IsHomotopyCartesian sSetFact a p pa' pb' w') :
    IsHomotopyCartesian sSetFact a p pa pb w :=
  (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a p pa pb w a p pa' pb' w' (𝟙 _)
    (𝟙 _) (𝟙 _) c (by simp) (by simp) (by simp [hca]) (by simp [hcb])
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_id _) hc).2 h'

/-- A map is sharp if every simplex of its base lifts to the base of a sharp pullback of it
along one of two jointly surjective maps. -/
lemma isSharp_of_isPushout_base {X Y₀ Y₁ Y₂ Y₁₂ : SSet.{u}} {g : Y₀ ⟶ Y₁} {k : Y₀ ⟶ Y₂}
    {sY₁ : Y₁ ⟶ Y₁₂} {sY₂ : Y₂ ⟶ Y₁₂} (hY : IsPushout g k sY₁ sY₂) (q : X ⟶ Y₁₂)
    {X₁ X₂ : SSet.{u}} {r₁ : X₁ ⟶ X} {r₂ : X₂ ⟶ X} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    (h₁ : IsPullback r₁ p₁ q sY₁) (h₂ : IsPullback r₂ p₂ q sY₂) (hp₁ : IsSharp p₁)
    (hp₂ : IsSharp p₂) : IsSharp q := by
  refine isSharp_of_simplex_lifts q fun n b => ?_
  have hYn := hY.map ((evaluation _ _).obj (Opposite.op n))
  simp only [evaluation_obj_map] at hYn
  rcases Types.eq_or_eq_of_isPushout hYn (SSet.yonedaEquiv b) with ⟨y, hy⟩ | ⟨y, hy⟩
  · refine ⟨_, _, _, _, _, SSet.yonedaEquiv.symm y, h₁, hp₁, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hy
  · refine ⟨_, _, _, _, _, SSet.yonedaEquiv.symm y, h₂, hp₂, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hy

/-! ### Step 1: both transition squares strict pullbacks -/

/-- **Strict case.** If both transition squares are strict pullbacks (and the base leg `k` is
mono), both endpoint object-to-pushout squares are strict pullbacks and `q` is sharp. -/
theorem gluing_strict {X₀ X₁ X₂ X₁₂ Y₀ Y₁ Y₂ Y₁₂ : SSet.{u}}
    {f : X₀ ⟶ X₁} {i : X₀ ⟶ X₂} {g : Y₀ ⟶ Y₁} {k : Y₀ ⟶ Y₂} [Mono k]
    {p₀ : X₀ ⟶ Y₀} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    {rX₁ : X₁ ⟶ X₁₂} {rX₂ : X₂ ⟶ X₁₂} {sY₁ : Y₁ ⟶ Y₁₂} {sY₂ : Y₂ ⟶ Y₁₂} {q : X₁₂ ⟶ Y₁₂}
    (hX : IsPushout f i rX₁ rX₂) (hY : IsPushout g k sY₁ sY₂)
    (hq₁ : rX₁ ≫ q = p₁ ≫ sY₁) (hq₂ : rX₂ ≫ q = p₂ ≫ sY₂)
    (h₁ : IsPullback f p₀ p₁ g) (h₂ : IsPullback i p₀ p₂ k)
    (hp₁ : IsSharp p₁) (hp₂ : IsSharp p₂) :
    IsPullback rX₁ p₁ q sY₁ ∧ IsPullback rX₂ p₂ q sY₂ ∧ IsSharp q := by
  have vk := Adhesive.van_kampen' hY
  have hpb := (vk f i rX₁ rX₂ p₀ p₁ p₂ q h₁ h₂ ⟨hq₁⟩ ⟨hq₂⟩ ⟨hX.w⟩).1 hX
  exact ⟨hpb.1, hpb.2, isSharp_of_isPushout_base hY q hpb.1 hpb.2 hp₁ hp₂⟩

/-! ### Step 2: the right transition square a strict pullback -/

/-- **Second case.** The left transition square homotopy cartesian, the right one a strict
pullback, `i`, `k` mono and `p₁`, `p₂` sharp. -/
theorem gluing_rightStrict {X₀ X₁ X₂ X₁₂ Y₀ Y₁ Y₂ Y₁₂ : SSet.{u}}
    {f : X₀ ⟶ X₁} {i : X₀ ⟶ X₂} {g : Y₀ ⟶ Y₁} {k : Y₀ ⟶ Y₂} [Mono i] [Mono k]
    {p₀ : X₀ ⟶ Y₀} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    {rX₁ : X₁ ⟶ X₁₂} {rX₂ : X₂ ⟶ X₁₂} {sY₁ : Y₁ ⟶ Y₁₂} {sY₂ : Y₂ ⟶ Y₁₂} {q : X₁₂ ⟶ Y₁₂}
    (hX : IsPushout f i rX₁ rX₂) (hY : IsPushout g k sY₁ sY₂)
    (hq₁ : rX₁ ≫ q = p₁ ≫ sY₁) (hq₂ : rX₂ ≫ q = p₂ ≫ sY₂)
    (w₁ : p₀ ≫ g = f ≫ p₁) (hc₁ : IsHomotopyCartesian sSetFact g p₁ p₀ f w₁)
    (h₂ : IsPullback i p₀ p₂ k) (hp₁ : IsSharp p₁) (hp₂ : IsSharp p₂) :
    IsSharp q ∧
      IsHomotopyCartesian sSetFact sY₁ q p₁ rX₁ hq₁.symm ∧
      IsHomotopyCartesian sSetFact sY₂ q p₂ rX₂ hq₂.symm ∧
      IsHomotopyCartesian sSetFact (g ≫ sY₁) q p₀ (f ≫ rX₁)
        (by rw [Category.assoc, hq₁, reassoc_of% w₁]) := by
  -- `U = X₁ ×_{Y₁} Y₀` and the weak comparison `c : X₀ → U`
  have hU : IsPullback (pullback.fst p₁ g) (pullback.snd p₁ g) p₁ g := IsPullback.of_hasPullback _ _
  set uX := pullback.fst p₁ g
  set uY := pullback.snd p₁ g
  set c : X₀ ⟶ pullback p₁ g := pullback.lift f p₀ w₁.symm with hc_def
  have hcX : c ≫ uX = f := pullback.lift_fst _ _ _
  have hcY : c ≫ uY = p₀ := pullback.lift_snd _ _ _
  have hcW : weakEquivalences SSet.{u} c :=
    (isHomotopyCartesian_iff_of_isSharp g p₁ p₀ f w₁ hp₁).1 hc₁
  have huY : IsSharp uY := IsSharp.of_isPullback hU hp₁
  have hp₀ : IsSharp p₀ := IsSharp.of_isPullback h₂ hp₂
  -- `V = X₂ ⊔_{X₀} U` and weak pushout extension
  have hV : IsPushout i c (pushout.inl i c) (pushout.inr i c) := IsPushout.of_hasPushout _ _
  set rV := pushout.inl i c
  set sV := pushout.inr i c
  have hw : i ≫ p₂ = c ≫ uY ≫ k := by rw [reassoc_of% hcY, h₂.w]
  have hext := TwoSidedGrothendieckInvariance.SharpPushout.simplicial_sharp_weak_pushout_extension hV uY k p₂ hw hcW
    (by rw [hcY]; exact hp₀) huY (Or.inl inferInstance) hp₂
  set d := TwoSidedGrothendieckInvariance.SharpPushout.descB hV uY k p₂ hw
  have hrd : rV ≫ d = p₂ := TwoSidedGrothendieckInvariance.SharpPushout.r_descB hV uY k p₂ hw
  have hsd : sV ≫ d = uY ≫ k := TwoSidedGrothendieckInvariance.SharpPushout.s_descB hV uY k p₂ hw
  have : Mono sV := Adhesive.mono_of_isPushout_of_mono_left hV
  -- the bottom square `U → V` over `Y₀ → Y₂` is a pullback
  have h₂' : IsPullback sV uY d k := by
    refine SSet.isPullback_bottom_of_pushout_top hV hsd ?_
    rw [hcY, hrd]; exact h₂
  -- the new span `X₁ ← U → V` has the same pushout
  have hdesc : i ≫ rX₂ = c ≫ uX ≫ rX₁ := by rw [reassoc_of% hcX, hX.w]
  set r' := hV.desc rX₂ (uX ≫ rX₁) hdesc
  have hrr' : rV ≫ r' = rX₂ := hV.inl_desc _ _ _
  have hsr' : sV ≫ r' = uX ≫ rX₁ := hV.inr_desc _ _ _
  have hX' : IsPushout uX sV rX₁ r' := by
    refine IsPushout.of_left (h₁₁ := c) (h₂₁ := rV) ?_ hsr'.symm hV.flip
    rw [hcX, hrr']; exact hX
  have hq' : r' ≫ q = d ≫ sY₂ := by
    refine hV.hom_ext ?_ ?_
    · rw [reassoc_of% hrr', hq₂, reassoc_of% hrd]
    · rw [reassoc_of% hsr', hq₁, reassoc_of% hsd, ← hY.w, ← reassoc_of% hU.w]
  obtain ⟨hpb₁, hpb₂, hq⟩ := gluing_strict hX' hY hq₁ hq' hU h₂' hp₁ hext.2
  refine ⟨hq, hc_of_isPullback hpb₁ hq _, ?_, ?_⟩
  · exact hc_of_corner _ hq'.symm rV hrd hrr' hext.1 (hc_of_isPullback hpb₂ hq _)
  · exact hc_of_corner _ (by rw [Category.assoc, hq₁, reassoc_of% hU.w]) c hcY (by rw [reassoc_of% hcX])
      hcW (hc_of_isPullback (hU.paste_horiz hpb₁) hq _)

/-! ### Step 3: the general case -/

/-- **Sharp mono span gluing.** Let `X₁ ←f− X₀ −i→ X₂` map strictly (by
`p₀, p₁, p₂`) to `Y₁ ←g− Y₀ −k→ Y₂`, with `i` and `k` mono (`f`, `g` arbitrary). Suppose each
`pⱼ` is sharp and both transition squares are homotopy cartesian. For pushouts
`X₁₂ = X₁ ⊔_{X₀} X₂`, `Y₁₂ = Y₁ ⊔_{Y₀} Y₂` and the induced map `q : X₁₂ ⟶ Y₁₂`, `q` is sharp and
each of the three object-to-pushout squares (for `X₁`, `X₂` and `X₀`) is homotopy cartesian. -/
theorem simplicial_sharp_mono_span_gluing {X₀ X₁ X₂ X₁₂ Y₀ Y₁ Y₂ Y₁₂ : SSet.{u}}
    {f : X₀ ⟶ X₁} {i : X₀ ⟶ X₂} {g : Y₀ ⟶ Y₁} {k : Y₀ ⟶ Y₂} [Mono i] [Mono k]
    {p₀ : X₀ ⟶ Y₀} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
    {rX₁ : X₁ ⟶ X₁₂} {rX₂ : X₂ ⟶ X₁₂} {sY₁ : Y₁ ⟶ Y₁₂} {sY₂ : Y₂ ⟶ Y₁₂} {q : X₁₂ ⟶ Y₁₂}
    (hX : IsPushout f i rX₁ rX₂) (hY : IsPushout g k sY₁ sY₂)
    (hq₁ : rX₁ ≫ q = p₁ ≫ sY₁) (hq₂ : rX₂ ≫ q = p₂ ≫ sY₂)
    (w₁ : p₀ ≫ g = f ≫ p₁) (w₂ : p₀ ≫ k = i ≫ p₂)
    (hc₁ : IsHomotopyCartesian sSetFact g p₁ p₀ f w₁)
    (hc₂ : IsHomotopyCartesian sSetFact k p₂ p₀ i w₂)
    (hp₀ : IsSharp p₀) (hp₁ : IsSharp p₁) (hp₂ : IsSharp p₂) :
    IsSharp q ∧
      IsHomotopyCartesian sSetFact sY₁ q p₁ rX₁ hq₁.symm ∧
      IsHomotopyCartesian sSetFact sY₂ q p₂ rX₂ hq₂.symm ∧
      IsHomotopyCartesian sSetFact (g ≫ sY₁) q p₀ (f ≫ rX₁)
        (by rw [Category.assoc, hq₁, reassoc_of% w₁]) := by
  -- `U = X₂ ×_{Y₂} Y₀` and the weak mono comparison `c : X₀ → U`
  have hU : IsPullback (pullback.fst p₂ k) (pullback.snd p₂ k) p₂ k := IsPullback.of_hasPullback _ _
  set uX := pullback.fst p₂ k
  set uY := pullback.snd p₂ k
  set c : X₀ ⟶ pullback p₂ k := pullback.lift i p₀ w₂.symm with hc_def
  have hcX : c ≫ uX = i := pullback.lift_fst _ _ _
  have hcY : c ≫ uY = p₀ := pullback.lift_snd _ _ _
  have hcW : weakEquivalences SSet.{u} c :=
    (isHomotopyCartesian_iff_of_isSharp k p₂ p₀ i w₂ hp₂).1 hc₂
  have : Mono c := by
    have : Mono (c ≫ uX) := by rw [hcX]; infer_instance
    exact mono_of_mono c uX
  have huY : IsSharp uY := IsSharp.of_isPullback hU hp₂
  have : Mono uX := inferInstanceAs (Mono (pullback.fst p₂ k))
  -- `V = X₁ ⊔_{X₀} U` and weak pushout extension
  have hV : IsPushout f c (pushout.inl f c) (pushout.inr f c) := IsPushout.of_hasPushout _ _
  set rV := pushout.inl f c
  set sV := pushout.inr f c
  have hw : f ≫ p₁ = c ≫ uY ≫ g := by rw [reassoc_of% hcY, w₁]
  have hext := TwoSidedGrothendieckInvariance.SharpPushout.simplicial_sharp_weak_pushout_extension hV uY g p₁ hw hcW
    (by rw [hcY]; exact hp₀) huY (Or.inr inferInstance) hp₁
  set d := TwoSidedGrothendieckInvariance.SharpPushout.descB hV uY g p₁ hw
  have hrd : rV ≫ d = p₁ := TwoSidedGrothendieckInvariance.SharpPushout.r_descB hV uY g p₁ hw
  have hsd : sV ≫ d = uY ≫ g := TwoSidedGrothendieckInvariance.SharpPushout.s_descB hV uY g p₁ hw
  -- the new span `V ← U → X₂` has the same pushout
  have hdesc : f ≫ rX₁ = c ≫ uX ≫ rX₂ := by rw [reassoc_of% hcX, hX.w]
  set r' := hV.desc rX₁ (uX ≫ rX₂) hdesc
  have hrr' : rV ≫ r' = rX₁ := hV.inl_desc _ _ _
  have hsr' : sV ≫ r' = uX ≫ rX₂ := hV.inr_desc _ _ _
  have hX' : IsPushout sV uX r' rX₂ := by
    refine IsPushout.of_top (v₁₁ := c) (v₁₂ := rV) ?_ hsr' hV
    rw [hcX, hrr']; exact hX
  have hq' : r' ≫ q = d ≫ sY₁ := by
    refine hV.hom_ext ?_ ?_
    · rw [reassoc_of% hrr', hq₁, reassoc_of% hrd]
    · rw [reassoc_of% hsr', hq₂, reassoc_of% hsd, hY.w, ← reassoc_of% hU.w]
  -- the new left transition square is homotopy cartesian by invariance
  have w₁' : uY ≫ g = sV ≫ d := hsd.symm
  have hc₁' : IsHomotopyCartesian sSetFact g d uY sV w₁' :=
    (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence g p₁ p₀ f w₁ g d uY sV w₁' (𝟙 _)
      rV (𝟙 _) c (by simp) (by simp [hrd]) (by simp [hcY]) hV.w
      (SSetW.isWeakEquivalence_id _) hext.1 (SSetW.isWeakEquivalence_id _) hcW).1 hc₁
  obtain ⟨hq, hV₁, hV₂, hV₀⟩ :=
    gluing_rightStrict hX' hY hq' hq₂ w₁' hc₁' hU hext.2 hp₂
  refine ⟨hq, ?_, hV₂, ?_⟩
  · exact hc_of_corner _ _ rV hrd hrr' hext.1 hV₁
  · exact hc_of_corner _ _ c hcY (by rw [← hrr', reassoc_of% hV.w]) hcW hV₀

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck
