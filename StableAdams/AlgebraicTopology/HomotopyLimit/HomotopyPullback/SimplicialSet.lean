module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial homotopy-cartesian calculus

For the convention
`ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact` (the
selected Kan–Quillen weak equivalences, Mathlib's pullbacks of simplicial sets):

* `sSet_isHomotopyCartesian_iff_of_factorization`: computation with any factorization
  `B → F → C`, first map weak, second a Kan fibration;
* `sSet_isHomotopyCartesian_iff_of_weakEquivalence`: invariance (both directions) under a strict
  map of squares weak at all four corners (right properness `PuncturedCellRetraction.isRightProper`);
* `isHomotopyCartesian_paste_iff` (generic, any model category with chosen factorizations) and
  `sSet_isHomotopyCartesian_paste_iff`, `sSet_isHomotopyCartesian_paste`: horizontal pasting —
  for a ladder `X₀ → X₁ → X₂` over `Y₀ → Y₁ → Y₂`, when the right square is homotopy cartesian,
  the left square is homotopy cartesian iff the outer rectangle is;
* `sSet_isHomotopyCartesian_whiskerRight`: the product of a homotopy-cartesian square with any
  fixed simplicial set `K` is homotopy cartesian;
* `sSet_isHomotopyCartesian_of_isPullback`: a strict pullback of a Kan fibration is homotopy
  cartesian.

No nonemptiness hypothesis appears anywhere (empty objects are included).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory
  CartesianMonoidalCategory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

section Generic

variable {C : Type u} [Category.{v} C] [ModelCategory C]
  (F : FunctorialFactorizationData (trivialCofibrations C) (fibrations C))

/-- **Horizontal pasting.** For a ladder `X₀ --f₀--> X₁ --f₁--> X₂` over
`Y₀ --g₀--> Y₁ --g₁--> Y₂` with verticals `vᵢ : Xᵢ ⟶ Yᵢ`, if the right square is homotopy
cartesian, then the left square is homotopy cartesian iff the outer rectangle is. -/
theorem isHomotopyCartesian_paste_iff {X₀ X₁ X₂ Y₀ Y₁ Y₂ : C}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hr : IsHomotopyCartesian F g₁ v₂ v₁ f₁ wr) :
    IsHomotopyCartesian F g₀ v₁ v₀ f₀ wl ↔
      IsHomotopyCartesian F (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) := by
  set p := fibRepP F v₂
  set j := fibRepI F v₂
  set c := comparison F g₁ v₂ v₁ f₁ wr
  set q := pullback.fst g₁ p
  have hc : WeakEquivalence c := (weakEquivalence_iff _).2 hr
  have hq : Fibration q := fibration_pullback_fst g₁ p
  have hcq : c ≫ q = v₁ := comparison_fst F g₁ v₂ v₁ f₁ wr
  rw [isHomotopyCartesian_iff_of_factorization F g₀ v₁ v₀ f₀ wl c q hcq]
  have sq : IsPullback (pullback.fst g₀ q) (pullback.snd g₀ q ≫ pullback.snd g₁ p) (g₀ ≫ g₁) p :=
    (IsPullback.paste_horiz (IsPullback.of_hasPullback g₀ q).flip
      (IsPullback.of_hasPullback g₁ p).flip).flip
  let e := sq.isoPullback
  have key : pullback.lift v₀ (f₀ ≫ c) (by rw [Category.assoc, hcq, wl]) ≫ e.hom =
      comparison F (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst, comparison_fst]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd_assoc,
        comparison_snd, Category.assoc, Category.assoc]
      exact congrArg (f₀ ≫ ·) (comparison_snd F g₁ v₂ v₁ f₁ wr)
  unfold IsHomotopyCartesian
  rw [← key, ← weakEquivalence_iff]
  constructor
  · intro h; infer_instance
  · intro h; exact weakEquivalence_of_postcomp _ e.hom

end Generic

section Simplicial

open SSet SSet.modelCategoryQuillen

attribute [local instance] KanQuillen.modelCategory

/-- Factorization independence for simplicial sets. -/
theorem sSet_isHomotopyCartesian_iff_of_factorization {A B D P Z : SSet.{u}} (a : A ⟶ D)
    (b : B ⟶ D) (pa : P ⟶ A) (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (j : B ⟶ Z) (p : Z ⟶ D)
    (hjp : j ≫ p = b) (hj : SSetW.IsWeakEquivalence j) (hp : (J.{u}.rlp) p) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔
      SSetW.IsWeakEquivalence (pullback.lift pa (pb ≫ j) (by rw [Category.assoc, hjp, w]) :
        P ⟶ pullback a p) := by
  have : WeakEquivalence j := (KanQuillen.weakEquivalence_iff j).2 hj
  have : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 (by rw [fibrations_eq]; exact hp)
  rw [isHomotopyCartesian_iff_of_factorization sSetFact a b pa pb w j p hjp,
    KanQuillen.weakEquivalence_iff]

/-- Invariance under strict maps of squares weak at all four corners. -/
theorem sSet_isHomotopyCartesian_iff_of_weakEquivalence
    {A B D P A' B' D' P' : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (a' : A' ⟶ D') (b' : B' ⟶ D') (pa' : P' ⟶ A')
    (pb' : P' ⟶ B') (w' : pa' ≫ a' = pb' ≫ b') (αA : A ⟶ A') (αB : B ⟶ B') (αD : D ⟶ D')
    (αP : P ⟶ P') (wa : a ≫ αD = αA ≫ a') (wb : b ≫ αD = αB ≫ b')
    (hA : pa ≫ αA = αP ≫ pa') (hB : pb ≫ αB = αP ≫ pb') (hαA : SSetW.IsWeakEquivalence αA)
    (hαB : SSetW.IsWeakEquivalence αB) (hαD : SSetW.IsWeakEquivalence αD)
    (hαP : SSetW.IsWeakEquivalence αP) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ IsHomotopyCartesian sSetFact a' b' pa' pb' w' := by
  have := (KanQuillen.weakEquivalence_iff αA).2 hαA
  have := (KanQuillen.weakEquivalence_iff αB).2 hαB
  have := (KanQuillen.weakEquivalence_iff αD).2 hαD
  have := (KanQuillen.weakEquivalence_iff αP).2 hαP
  exact isHomotopyCartesian_iff_of_weakEquivalence sSetFact a b pa pb w a' b' pa' pb' w' αA αB
    αD αP wa wb hA hB

/-- Horizontal pasting for simplicial sets. -/
theorem sSet_isHomotopyCartesian_paste_iff {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hr : IsHomotopyCartesian sSetFact g₁ v₂ v₁ f₁ wr) :
    IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl ↔
      IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
        (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) :=
  isHomotopyCartesian_paste_iff sSetFact f₀ f₁ g₀ g₁ v₀ v₁ v₂ wl wr hr

/-- Horizontal pasting: two homotopy-cartesian squares paste to a homotopy-cartesian
rectangle. -/
theorem sSet_isHomotopyCartesian_paste {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}}
    (f₀ : X₀ ⟶ X₁) (f₁ : X₁ ⟶ X₂) (g₀ : Y₀ ⟶ Y₁) (g₁ : Y₁ ⟶ Y₂)
    (v₀ : X₀ ⟶ Y₀) (v₁ : X₁ ⟶ Y₁) (v₂ : X₂ ⟶ Y₂)
    (wl : v₀ ≫ g₀ = f₀ ≫ v₁) (wr : v₁ ≫ g₁ = f₁ ≫ v₂)
    (hl : IsHomotopyCartesian sSetFact g₀ v₁ v₀ f₀ wl)
    (hr : IsHomotopyCartesian sSetFact g₁ v₂ v₁ f₁ wr) :
    IsHomotopyCartesian sSetFact (g₀ ≫ g₁) v₂ v₀ (f₀ ≫ f₁)
      (by rw [← Category.assoc, wl, Category.assoc, wr, Category.assoc]) :=
  (sSet_isHomotopyCartesian_paste_iff f₀ f₁ g₀ g₁ v₀ v₁ v₂ wl wr hr).1 hl

/-- A strict pullback of a Kan fibration is homotopy cartesian. -/
theorem sSet_isHomotopyCartesian_of_isPullback {A B D P : SSet.{u}} {a : A ⟶ D} {b : B ⟶ D}
    {pa : P ⟶ A} {pb : P ⟶ B} (h : IsPullback pa pb a b) (hb : (J.{u}.rlp) b) :
    IsHomotopyCartesian sSetFact a b pa pb h.w := by
  have : Fibration b := (HomotopicalAlgebra.fibration_iff b).2 (by rw [fibrations_eq]; exact hb)
  exact isHomotopyCartesian_of_isPullback sSetFact h

/-! ### Products with a fixed simplicial set -/

/-- A square of simplicial sets is a pullback if it is so in every degree. -/
lemma isPullback_of_app {P X Y Z : SSet.{u}} {t : P ⟶ X} {l : P ⟶ Y} {r : X ⟶ Z} {b : Y ⟶ Z}
    (w : t ≫ r = l ≫ b)
    (h : ∀ n, IsPullback (t.app n) (l.app n) (r.app n) (b.app n)) : IsPullback t l r b := by
  refine ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ fun n => ?_⟩⟩
  exact (isLimitMapConePullbackConeEquiv _ w).2 (h n).isLimit

lemma isPullback_whiskerRight {P X Y Z : SSet.{u}} {t : P ⟶ X} {l : P ⟶ Y} {r : X ⟶ Z}
    {b : Y ⟶ Z} (h : IsPullback t l r b) (K : SSet.{u}) :
    IsPullback (t ▷ K) (l ▷ K) (r ▷ K) (b ▷ K) := by
  have wK : (t ▷ K) ≫ (r ▷ K) = (l ▷ K) ≫ (b ▷ K) := by
    rw [← comp_whiskerRight, h.w, comp_whiskerRight]
  refine isPullback_of_app wK fun n => ?_
  have hn := (Types.isPullback_iff _ _ _ _).1 (h.map ((evaluation _ _).obj n))
  obtain ⟨_, h₁, h₂⟩ := hn
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun φ => NatTrans.app φ n) wK
  · rintro ⟨x, k⟩ ⟨y, k'⟩ ⟨e₁, e₂⟩
    have e₁' := congrArg Prod.fst e₁
    have e₂' := congrArg Prod.fst e₂
    have ek := congrArg Prod.snd e₁
    exact Prod.ext (h₁ x y ⟨e₁', e₂'⟩) ek
  · rintro ⟨x, k⟩ ⟨y, k'⟩ e
    obtain ⟨z, hz₁, hz₂⟩ := h₂ x y (congrArg Prod.fst e)
    have ek : k = k' := congrArg Prod.snd e
    subst ek
    exact ⟨(z, k), Prod.ext hz₁ rfl, Prod.ext hz₂ rfl⟩

lemma isPullback_whiskerRight_fst {X Y : SSet.{u}} (f : X ⟶ Y) (K : SSet.{u}) :
    IsPullback (f ▷ K) (fst X K) (fst Y K) f := by
  refine isPullback_of_app (whiskerRight_fst f K) fun n => ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun φ => NatTrans.app φ n) (whiskerRight_fst f K)
  · rintro ⟨x, k⟩ ⟨y, k'⟩ ⟨e₁, e₂⟩
    have ek : k = k' := congrArg Prod.snd e₁
    exact Prod.ext e₂ ek
  · rintro ⟨y, k⟩ x e
    exact ⟨(x, k), Prod.ext e.symm rfl, rfl⟩

lemma kanFibration_whiskerRight {X Y : SSet.{u}} {p : X ⟶ Y} (hp : (J.{u}.rlp) p)
    (K : SSet.{u}) : (J.{u}.rlp) (p ▷ K) := by
  have : fibrations SSet.{u} p := by rw [fibrations_eq]; exact hp
  have h := (fibrations SSet.{u}).of_isPullback (isPullback_whiskerRight_fst p K).flip this
  rwa [fibrations_eq] at h

/-- **Products with a fixed simplicial set preserve homotopy-cartesian squares.** -/
theorem sSet_isHomotopyCartesian_whiskerRight {A B D P : SSet.{u}} (a : A ⟶ D) (b : B ⟶ D)
    (pa : P ⟶ A) (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b)
    (h : IsHomotopyCartesian sSetFact a b pa pb w) (K : SSet.{u}) :
    IsHomotopyCartesian sSetFact (a ▷ K) (b ▷ K) (pa ▷ K) (pb ▷ K)
      (by rw [← comp_whiskerRight, w, comp_whiskerRight]) := by
  set j := fibRepI sSetFact b
  set p := fibRepP sSetFact b
  have hjp : j ≫ p = b := fibRep_fac sSetFact b
  have hj : SSetW.IsWeakEquivalence j :=
    (KanQuillen.weakEquivalence_iff j).1 inferInstance
  have hp : (J.{u}.rlp) p := by
    have := fibration_fibRepP sSetFact b
    rwa [fibrations_eq] at this
  rw [sSet_isHomotopyCartesian_iff_of_factorization (a ▷ K) (b ▷ K) (pa ▷ K) (pb ▷ K) _
    (j ▷ K) (p ▷ K) (by rw [← comp_whiskerRight, hjp])
    (SSetW.isWeakEquivalence_whiskerRight hj K) (kanFibration_whiskerRight hp K)]
  have hc : SSetW.IsWeakEquivalence (comparison sSetFact a b pa pb w) :=
    (sSetIsHomotopyCartesian_iff a b pa pb w).1 h
  have sq := isPullback_whiskerRight (IsPullback.of_hasPullback a p) K
  let e := sq.isoPullback
  have key : comparison sSetFact a b pa pb w ▷ K ≫ e.hom =
      pullback.lift (pa ▷ K) ((pb ▷ K) ≫ (j ▷ K))
        (by rw [← comp_whiskerRight, ← comp_whiskerRight, ← comp_whiskerRight,
          Category.assoc, hjp, w]) := by
    apply pullback.hom_ext
    · rw [Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst,
        ← comp_whiskerRight, comparison_fst]
    · rw [Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
        ← comp_whiskerRight, comparison_snd, comp_whiskerRight]
  rw [← key]
  exact SSetW.IsWeakEquivalence.comp (SSetW.isWeakEquivalence_whiskerRight hc K)
    (SSetW.isWeakEquivalence_of_isIso e.hom)

end Simplicial

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel
