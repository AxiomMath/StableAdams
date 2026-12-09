module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Small sharp/homotopy-cartesian tools

* `hc_of_iso_left`: homotopy-cartesianness is transported along isomorphisms of the left column;
* `isSharp_of_iso`: sharpness is transported along isomorphisms of arrows;
* `isPullback_whiskerLeft_sq`: `A ⊗ K → A ⊗ L` over `B ⊗ K → B ⊗ L` (maps `p ▷ -`) is a pullback;
* `hc_of_isEmpty`: a square with empty lower left corner, over a sharp map, is homotopy cartesian;
* `spanBase`: **finite span base comparison** — for pushouts along monomorphisms mapping to a fixed
  sharp map, homotopy-cartesian squares from the three pieces give a homotopy-cartesian square
  from the pushout (van Kampen + gluing lemma).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

attribute [local instance] KanQuillen.modelCategory

/-! `SSet`-specialized pullback simp lemmas (the generic ones do not fire through the instance
path of `SSet`). -/

@[reassoc (attr := simp)]
lemma lift_fst' {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (w : a ≫ f = b ≫ g) : pullback.lift a b w ≫ pullback.fst f g = a := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma lift_snd' {W X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (a : W ⟶ X) (b : W ⟶ Y)
    (w : a ≫ f = b ≫ g) : pullback.lift a b w ≫ pullback.snd f g = b := pullback.lift_snd _ _ _

/-- Transport of homotopy-cartesianness along isomorphisms of the left column. -/
lemma hc_of_iso_left {P A X B P' A' : SSet.{u}} {a : A ⟶ B} {p : X ⟶ B} {pa : P ⟶ A}
    {pb : P ⟶ X} {w : pa ≫ a = pb ≫ p} (h : IsHomotopyCartesian sSetFact a p pa pb w)
    (eP : P' ⟶ P) (eA : A' ⟶ A) [IsIso eP] [IsIso eA] {a' : A' ⟶ B} {pa' : P' ⟶ A'}
    {pb' : P' ⟶ X} (ha : eA ≫ a = a') (hpa : pa' ≫ eA = eP ≫ pa) (hb : eP ≫ pb = pb')
    (w' : pa' ≫ a' = pb' ≫ p) :
    IsHomotopyCartesian sSetFact a' p pa' pb' w' := by
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence a' p pa' pb' w' a p pa pb w
    eA (𝟙 _) (𝟙 _) eP (by rw [Category.comp_id, ha]) (by simp) hpa (by rw [Category.comp_id, hb])
    (SSetW.isWeakEquivalence_of_isIso _) (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_of_isIso _)).2 h

/-- Sharpness along an isomorphism of arrows. -/
lemma isSharp_of_iso {X B X' B' : SSet.{u}} {q : X ⟶ B} (hq : IsSharp q) {q' : X' ⟶ B'}
    (eX : X' ⟶ X) (eB : B' ⟶ B) [IsIso eX] [IsIso eB] (h : eX ≫ q = q' ≫ eB) : IsSharp q' :=
  IsSharp.of_isPullback (IsPullback.of_horiz_isIso ⟨h⟩) hq

/-- The square `A ◁ f`, `p ▷ K`, `p ▷ L`, `B ◁ f` is a pullback. -/
lemma isPullback_whiskerLeft_sq {A B K L : SSet.{u}} (p : A ⟶ B) (f : K ⟶ L) :
    IsPullback (A ◁ f) (p ▷ K) (p ▷ L) (B ◁ f) := by
  have w : (A ◁ f) ≫ (p ▷ L) = (p ▷ K) ≫ (B ◁ f) := (whisker_exchange p f).symm
  refine PointedSimplicialSetModel.isPullback_of_app w fun n => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨congrArg (fun φ => NatTrans.app φ n) w, ?_, ?_⟩
  · rintro ⟨x, k⟩ ⟨y, k'⟩ ⟨e₁, e₂⟩
    have e₁' := congrArg Prod.fst e₁
    have e₂' := congrArg Prod.snd e₂
    exact Prod.ext e₁' e₂'
  · rintro ⟨x, l⟩ ⟨b, k⟩ e
    have e1 : p.app n x = b := congrArg Prod.fst e
    have e2 : l = f.app n k := congrArg Prod.snd e
    exact ⟨(x, k), Prod.ext rfl e2.symm, Prod.ext e1 rfl⟩

/-- Simplicial sets with no simplices are initial. -/
noncomputable def isInitial_of_isEmpty {Z : SSet.{u}} (h : ∀ n, IsEmpty (Z.obj n)) : IsInitial Z :=
  IsInitial.ofUniqueHom (fun W => ⟨fun n => TypeCat.ofHom fun z => (h n).elim z, fun n m g => by
    ext z; exact (h n).elim z⟩) (fun W f => by ext n z; exact (h n).elim z)

/-- **A square with empty left column is homotopy cartesian** (against any sharp map). -/
lemma hc_of_isEmpty {P A X B : SSet.{u}} {a : A ⟶ B} {p : X ⟶ B} {pa : P ⟶ A} {pb : P ⟶ X}
    (w : pa ≫ a = pb ≫ p) (hp : IsSharp p) (hA : ∀ n, IsEmpty (A.obj n)) :
    IsHomotopyCartesian sSetFact a p pa pb w := by
  rw [isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hp]
  have hP : ∀ n, IsEmpty (P.obj n) := fun n => ⟨fun z => (hA n).elim (pa.app n z)⟩
  have hQ : ∀ n, IsEmpty ((pullback p a).obj n) := fun n =>
    ⟨fun z => (hA n).elim ((pullback.snd p a).app n z)⟩
  have : IsIso (pullback.lift pb pa w.symm) :=
    isIso_of_source_target_iso (isInitial_of_isEmpty hP) (isInitial_of_isEmpty hQ) _
  exact (weakEquivalences SSet.{u}).of_isIso _
where
  isIso_of_source_target_iso {P Q : SSet.{u}} (hP : IsInitial P) (hQ : IsInitial Q)
      (f : P ⟶ Q) : IsIso f :=
    ⟨⟨hQ.to P, hP.hom_ext _ _, hQ.hom_ext _ _⟩⟩

section SpanBase

variable {X₀ X₁ X₂ X₁₂ Y₀ Y₁ Y₂ Y₁₂ H T : SSet.{u}}
  {f : X₀ ⟶ X₁} {i : X₀ ⟶ X₂} {g : Y₀ ⟶ Y₁} {k : Y₀ ⟶ Y₂} [Mono i] [Mono k]
  {p₀ : X₀ ⟶ Y₀} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂}
  {rX₁ : X₁ ⟶ X₁₂} {rX₂ : X₂ ⟶ X₁₂} {sY₁ : Y₁ ⟶ Y₁₂} {sY₂ : Y₂ ⟶ Y₁₂} {q : X₁₂ ⟶ Y₁₂}

/-- The pullback of a pushout along a monomorphism to `T`, over `H ⟶ T`, is a pushout along a
monomorphism (van Kampen). -/
theorem isPushout_pullback (hY : IsPushout g k sY₁ sY₂) (h : H ⟶ T) (β : Y₁₂ ⟶ T) :
    IsPushout (pullback.map h (g ≫ sY₁ ≫ β) h (sY₁ ≫ β) (𝟙 _) g (𝟙 _) (by simp) (by simp))
      (pullback.map h (g ≫ sY₁ ≫ β) h (sY₂ ≫ β) (𝟙 _) k (𝟙 _) (by simp)
        (by rw [Category.comp_id, ← hY.w_assoc]))
      (pullback.map h (sY₁ ≫ β) h β (𝟙 _) sY₁ (𝟙 _) (by simp) (by simp))
      (pullback.map h (sY₂ ≫ β) h β (𝟙 _) sY₂ (𝟙 _) (by simp) (by simp)) ∧
    Mono (pullback.map h (g ≫ sY₁ ≫ β) h (sY₂ ≫ β) (𝟙 _) k (𝟙 _) (by simp)
        (by rw [Category.comp_id, ← hY.w_assoc])) := by
  have pbZ : ∀ {W : SSet.{u}} (s : W ⟶ Y₁₂) (t : W ⟶ T) (ht : s ≫ β = t),
      IsPullback (pullback.map h t h β (𝟙 _) s (𝟙 _) (by simp) (by simp [ht]))
        (pullback.snd h t) (pullback.snd h β) s := by
    intro W s t ht
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback h β)
    convert IsPullback.of_hasPullback h t using 1 <;> simp [pullback.map, ht]
  have pb₁ : IsPullback (pullback.map h (g ≫ sY₁ ≫ β) h (sY₁ ≫ β) (𝟙 _) g (𝟙 _) (by simp)
      (by simp)) (pullback.snd _ _) (pullback.snd _ _) g := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (pbZ sY₁ _ rfl)
    convert pbZ (g ≫ sY₁) (g ≫ sY₁ ≫ β) (Category.assoc _ _ _) using 1
    apply pullback.hom_ext <;> simp [pullback.map]
  have pb₂ : IsPullback (pullback.map h (g ≫ sY₁ ≫ β) h (sY₂ ≫ β) (𝟙 _) k (𝟙 _) (by simp)
      (by rw [Category.comp_id, ← hY.w_assoc])) (pullback.snd _ _) (pullback.snd _ _) k := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (pbZ sY₂ _ rfl)
    convert pbZ (k ≫ sY₂) (g ≫ sY₁ ≫ β) (by rw [Category.assoc, ← hY.w_assoc]) using 1
    apply pullback.hom_ext <;> simp [pullback.map]
  refine ⟨((Adhesive.van_kampen' hY) _ _ _ _ _ _ _ (pullback.snd h β) pb₁ pb₂
    ⟨pullback.lift_snd _ _ _⟩ ⟨pullback.lift_snd _ _ _⟩ ⟨?_⟩).2 ⟨pbZ sY₁ _ rfl, pbZ sY₂ _ rfl⟩,
    pb₂.mono_fst_of_mono⟩
  apply pullback.hom_ext <;> simp [pullback.map, hY.w]

/-- **Span base comparison over a fixed sharp map.** For pushouts `X₁₂ = X₁ ⊔_{X₀} X₂`,
`Y₁₂ = Y₁ ⊔_{Y₀} Y₂` along monomorphisms `i`, `k`, a map of the pushouts to a sharp map
`h : H ⟶ T` whose restrictions to `X₁`, `X₂` (and hence `X₀`) give homotopy-cartesian squares
gives a homotopy-cartesian square from the pushout. -/
theorem spanBase (hX : IsPushout f i rX₁ rX₂) (hY : IsPushout g k sY₁ sY₂)
    (hq₁ : rX₁ ≫ q = p₁ ≫ sY₁) (hq₂ : rX₂ ≫ q = p₂ ≫ sY₂)
    (w₁ : p₀ ≫ g = f ≫ p₁) (w₂ : p₀ ≫ k = i ≫ p₂)
    (h : H ⟶ T) (hh : IsSharp h) (α : X₁₂ ⟶ H) (β : Y₁₂ ⟶ T) (hw : q ≫ β = α ≫ h)
    (hc₀ : IsHomotopyCartesian sSetFact (g ≫ sY₁ ≫ β) h p₀ (f ≫ rX₁ ≫ α)
      (by simp only [Category.assoc]; rw [reassoc_of% w₁, ← reassoc_of% hq₁, hw]))
    (hc₁ : IsHomotopyCartesian sSetFact (sY₁ ≫ β) h p₁ (rX₁ ≫ α)
      (by simp only [Category.assoc]; rw [← reassoc_of% hq₁, hw]))
    (hc₂ : IsHomotopyCartesian sSetFact (sY₂ ≫ β) h p₂ (rX₂ ≫ α)
      (by simp only [Category.assoc]; rw [← reassoc_of% hq₂, hw])) :
    IsHomotopyCartesian sSetFact β h q α hw := by
  rw [isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hh] at hc₀ hc₁ hc₂ ⊢
  obtain ⟨hZ, hm⟩ := isPushout_pullback hY h β
  refine SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout' hX hZ _ _ _ _ ?_ ?_ ?_ ?_ hc₀ hc₁ hc₂
  · apply pullback.hom_ext <;> simp [pullback.map, w₁]
  · apply pullback.hom_ext <;> simp [pullback.map, w₂, ← hX.w_assoc]
  · apply pullback.hom_ext <;> simp [pullback.map, hq₁]
  · apply pullback.hom_ext <;> simp [pullback.map, hq₂]

end SpanBase

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
