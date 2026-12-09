module

public import StableAdams.Topology.Homotopy.Suspension.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Compactness.CompactlyGenerated.UniverseChange
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separation, compact generation and the closed ends of the interval mapping cone
-/

open Topology Set unitInterval

namespace StableAdams.AlgebraicPermutativeCategories

universe u v

namespace ConeTop

variable {U : Type u} {A : Type v} [TopologicalSpace U] [TopologicalSpace A] (f : C(U, A))

/-- The class map `* ⊔ A ⊔ U × I ⟶ M(f)`. -/
def mk : ConePre U A → Cone f := Quot.mk _

/-- The two ends `* ⊔ A` in the presentation. -/
def endPre : Unit ⊕ A → ConePre U A := Sum.elim (fun _ => Sum.inl ()) (fun a => Sum.inr (Sum.inl a))

/-- The inclusion of the ends `* ⊔ A ↪ M(f)`. -/
def coneEnd (e : Unit ⊕ A) : Cone f := mk f (endPre e)

/-- A cylinder point. -/
def cyl (u : U) (s : I) : Cone f := mk f (Sum.inr (Sum.inr (u, s)))

lemma cyl_zero (u : U) : cyl f u 0 = Cone.tip f := Quot.sound (ConeRel.tip u)

lemma cyl_one (u : U) : cyl f u 1 = coneEnd f (Sum.inr (f u)) := Quot.sound (ConeRel.base u)

lemma continuous_mk : Continuous (mk f) := continuous_quot_mk

lemma isQuotientMap_mk : IsQuotientMap (mk f) := isQuotientMap_quot_mk

lemma continuous_endPre : Continuous (endPre (U := U) (A := A)) :=
  continuous_const.sumElim (continuous_inr.comp continuous_inl)

lemma continuous_coneEnd : Continuous (coneEnd f) := (continuous_mk f).comp continuous_endPre

/-- A function out of the cone, given on the presentation. -/
def lift {Z : Type*} (g : ConePre U A → Z) (h0 : ∀ u, g (Sum.inr (Sum.inr (u, 0))) = g (Sum.inl ()))
    (h1 : ∀ u, g (Sum.inr (Sum.inr (u, 1))) = g (Sum.inr (Sum.inl (f u)))) : Cone f → Z :=
  Quot.lift g fun a b h => by cases h with
    | tip u => exact h0 u
    | base u => exact h1 u

lemma continuous_lift {Z : Type*} [TopologicalSpace Z] {g : ConePre U A → Z} (hg : Continuous g) (h0) (h1) :
    Continuous (lift f g h0 h1) := continuous_quot_lift _ hg

/-! ### The height function -/

/-- The height in the presentation: `0` at the tip, `1` on `A`, `s` at `(u, s)`. -/
def htPre : ConePre U A → I := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun p => p.2))

/-- The height `M(f) ⟶ I`. -/
def ht : Cone f → I := lift f htPre (fun _ => rfl) (fun _ => rfl)

lemma continuous_ht : Continuous (ht f) :=
  continuous_lift f (continuous_const.sumElim (continuous_const.sumElim continuous_snd)) _ _

/-! ### Recovering the ends -/

/-- The end a point lies on, if any. -/
noncomputable def endValPre : ConePre U A → Option (Unit ⊕ A) :=
  Sum.elim (fun _ => some (Sum.inl ())) (Sum.elim (fun a => some (Sum.inr a)) fun p =>
    if p.2 = 0 then some (Sum.inl ()) else if p.2 = 1 then some (Sum.inr (f p.1)) else none)

/-- The end a point of `M(f)` lies on, if any. -/
noncomputable def endVal : Cone f → Option (Unit ⊕ A) :=
  lift f (endValPre f) (fun u => by simp [endValPre]) (fun u => by simp [endValPre])

lemma endVal_coneEnd (e : Unit ⊕ A) : endVal f (coneEnd f e) = some e := by
  rcases e with ⟨⟩ | a <;> rfl

lemma coneEnd_injective : Function.Injective (coneEnd f) := fun e e' h => by
  have := congrArg (endVal f) h
  rwa [endVal_coneEnd, endVal_coneEnd, Option.some_inj] at this

lemma mem_range_coneEnd_iff (p : ConePre U A) (e : Unit ⊕ A) :
    mk f p = coneEnd f e ↔ endValPre f p = some e := by
  constructor
  · intro h; have := congrArg (endVal f) h; rwa [endVal_coneEnd] at this
  · intro h
    rcases p with ⟨⟩ | a | ⟨u, s⟩
    · cases h; rfl
    · cases h; rfl
    · simp only [endValPre, Sum.elim_inr] at h
      split_ifs at h with h0 h1
      · cases h; show cyl f u s = _; rw [h0, cyl_zero]; rfl
      · cases h; show cyl f u s = _; rw [h1, cyl_one]

/-- The inclusion of the ends `* ⊔ A ↪ M(f)` is a
closed embedding. -/
theorem isClosedEmbedding_coneEnd : IsClosedEmbedding (coneEnd f) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_coneEnd f) (coneEnd_injective f) ?_
  intro C hC
  rw [← (isQuotientMap_mk f).isClosed_preimage]
  have hpre : mk f ⁻¹' (coneEnd f '' C) = {p | ∃ e ∈ C, endValPre f p = some e} := by
    ext p; simp only [mem_preimage, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨e, he, h⟩; exact ⟨e, he, (mem_range_coneEnd_iff f p e).1 h.symm⟩
    · rintro ⟨e, he, h⟩; exact ⟨e, he, ((mem_range_coneEnd_iff f p e).2 h).symm⟩
  rw [hpre, isClosed_sum_iff, isClosed_sum_iff]
  have hCl : IsClosed (Sum.inl ⁻¹' C : Set Unit) := hC.preimage continuous_inl
  have hCr : IsClosed (Sum.inr ⁻¹' C : Set A) := hC.preimage continuous_inr
  refine ⟨isClosed_discrete _, ?_, ?_⟩
  · convert hCr using 1
    ext a; simp [endValPre]
  · have : (Sum.inr ⁻¹' (Sum.inr ⁻¹' {p | ∃ e ∈ C, endValPre f p = some e}) : Set (U × I)) =
        ({p : U × I | (p.2 : ℝ) = 0} ∩ {_p | Sum.inl () ∈ C}) ∪ ({p : U × I | (p.2 : ℝ) = 1} ∩ {p | f p.1 ∈ Sum.inr ⁻¹' C}) := by
      ext ⟨u, s⟩
      simp only [mem_preimage, mem_ofPred_eq, endValPre, Sum.elim_inr, mem_union, mem_inter_iff]
      have e0 : (s = 0) ↔ ((s : ℝ) = 0) := ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
      have e1 : (s = 1) ↔ ((s : ℝ) = 1) := ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
      split_ifs with h0 h1
      · simp [e0.1 h0]
      · simp [e1.1 h1]
      · simp [← e0, ← e1, h0, h1]
    rw [this]
    refine IsClosed.union (IsClosed.inter (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
      ?_) (IsClosed.inter (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
        (hCr.preimage (f.continuous.comp continuous_fst)))
    by_cases h : Sum.inl () ∈ C
    · simp [h]
    · simp [h]

/-! ### Separation -/

/-- A saturated open set: the points near the `A` end lying over `V`. -/
def nearEndPre (V : Set A) : ConePre U A → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun a => a ∈ V) fun p => (1 / 2 : ℝ) < p.2 ∧ f p.1 ∈ V)

lemma isOpen_nearEndPre {V : Set A} (hV : IsOpen V) : IsOpen {p | nearEndPre f V p} := by
  rw [isOpen_sum_iff, isOpen_sum_iff]
  refine ⟨by simp [nearEndPre], by simpa [nearEndPre] using hV, ?_⟩
  simp only [nearEndPre, preimage_ofPred_eq, Sum.elim_inr]
  exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).and
    (hV.preimage (f.continuous.comp continuous_fst))

/-- The open set of points near the `A` end over `V`. -/
def nearEnd (V : Set A) : Set (Cone f) :=
  {x | lift f (nearEndPre f V) (fun _ => by simp [nearEndPre]) (fun u => by
    simp [nearEndPre]; norm_num) x}

lemma isOpen_nearEnd {V : Set A} (hV : IsOpen V) : IsOpen (nearEnd f V) := by
  rw [← (isQuotientMap_mk f).isOpen_preimage]
  exact isOpen_nearEndPre f hV

/-- A saturated open set: the interior cylinder points over `W`. -/
def midPre (W : Set U) : ConePre U A → Prop :=
  Sum.elim (fun _ => False) (Sum.elim (fun _ => False) fun p => (0 : ℝ) < p.2 ∧ (p.2 : ℝ) < 1 ∧ p.1 ∈ W)

/-- The open set of interior cylinder points over `W`. -/
def mid (W : Set U) : Set (Cone f) :=
  {x | lift f (midPre W) (fun _ => by simp [midPre]) (fun u => by simp [midPre]) x}

lemma isOpen_mid {W : Set U} (hW : IsOpen W) : IsOpen (mid f W) := by
  rw [← (isQuotientMap_mk f).isOpen_preimage]
  show IsOpen {p | midPre W p}
  rw [isOpen_sum_iff, isOpen_sum_iff]
  refine ⟨by simp [midPre], by simp [midPre], ?_⟩
  simp only [midPre, preimage_ofPred_eq, Sum.elim_inr]
  exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).and
    ((isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const).and (hW.preimage continuous_fst))

lemma ht_mk (p : ConePre U A) : ht f (mk f p) = htPre p := rfl

/-- For Hausdorff `U` and `A` the cone is
Hausdorff. -/
theorem t2Space_cone [T2Space U] [T2Space A] : T2Space (Cone f) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hh : ht f x = ht f y
  · obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨q, rfl⟩ := Quot.exists_rep y
    change mk f p ≠ mk f q at hxy
    change htPre p = htPre q at hh
    -- classify the points by their common height
    have tipcase : ∀ r : ConePre U A, htPre r = 0 → mk f r = Cone.tip f := by
      rintro (⟨⟩ | a | ⟨u, s⟩) h
      · rfl
      · exact absurd (congrArg Subtype.val h) (by simp [htPre])
      · change s = 0 at h; subst h; exact cyl_zero f u
    have endcase : ∀ r : ConePre U A, htPre r = 1 → ∃ a, mk f r = coneEnd f (Sum.inr a) := by
      rintro (⟨⟩ | a | ⟨u, s⟩) h
      · exact absurd (congrArg Subtype.val h) (by simp [htPre])
      · exact ⟨a, rfl⟩
      · change s = 1 at h; subst h; exact ⟨f u, cyl_one f u⟩
    by_cases h0 : htPre p = 0
    · exact absurd ((tipcase p h0).trans (tipcase q (hh ▸ h0)).symm) hxy
    by_cases h1 : htPre p = 1
    · obtain ⟨a, ha⟩ := endcase p h1
      obtain ⟨a', ha'⟩ := endcase q (hh ▸ h1)
      have hxy' : coneEnd f (Sum.inr a) ≠ coneEnd f (Sum.inr a') := by rw [← ha, ← ha']; exact hxy
      change ∃ O O', IsOpen O ∧ IsOpen O' ∧ mk f p ∈ O ∧ mk f q ∈ O' ∧ Disjoint O O'
      rw [ha, ha']
      have hne : a ≠ a' := fun h => hxy' (by rw [h])
      obtain ⟨V, V', hV, hV', haV, haV', hd⟩ := t2_separation hne
      refine ⟨nearEnd f V, nearEnd f V', isOpen_nearEnd f hV, isOpen_nearEnd f hV', haV, haV', ?_⟩
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨r, rfl⟩ := Quot.exists_rep z
      rcases r with ⟨⟩ | b | ⟨u, s⟩
      · exact hz
      · exact Set.disjoint_left.1 hd hz hz'
      · exact Set.disjoint_left.1 hd hz.2 hz'.2
    · -- interior heights: both are cylinder points over distinct points of `U`
      obtain ⟨u, s, rfl⟩ : ∃ u s, p = Sum.inr (Sum.inr (u, s)) := by
        rcases p with ⟨⟩ | a | ⟨u, s⟩
        · exact absurd rfl h0
        · exact absurd rfl h1
        · exact ⟨u, s, rfl⟩
      obtain ⟨u', s', rfl⟩ : ∃ u s, q = Sum.inr (Sum.inr (u, s)) := by
        rcases q with ⟨⟩ | a | ⟨u, s⟩
        · exact (h0 hh).elim
        · exact (h1 hh).elim
        · exact ⟨u, s, rfl⟩
      change s = s' at hh
      subst hh
      have hne : u ≠ u' := fun h => hxy (by rw [h])
      have hs0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 (fun h => h0 (Subtype.ext h.symm))
      have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun h => h1 (Subtype.ext h))
      obtain ⟨W, W', hW, hW', huW, huW', hd⟩ := t2_separation hne
      refine ⟨mid f W, mid f W', isOpen_mid f hW, isOpen_mid f hW', ⟨hs0, hs1, huW⟩, ⟨hs0, hs1, huW'⟩, ?_⟩
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨r, rfl⟩ := Quot.exists_rep z
      rcases r with ⟨⟩ | b | ⟨v, t⟩
      · exact hz
      · exact hz
      · exact Set.disjoint_left.1 hd hz.2.2 hz'.2.2
  · obtain ⟨O, O', hO, hO', hxO, hyO', hd⟩ := t2_separation hh
    exact ⟨ht f ⁻¹' O, ht f ⁻¹' O', hO.preimage (continuous_ht f), hO'.preimage (continuous_ht f), hxO, hyO',
      hd.preimage _⟩

/-- For compactly generated `U` and `A` the cone
is compactly generated. -/
theorem compactlyGenerated_cone [CompactlyGeneratedSpace U] [CompactlyGeneratedSpace A] :
    CompactlyGeneratedSpace (Cone f) := by
  have : UCompactlyGeneratedSpace.{u} (U × I) := uCompactlyGeneratedSpace_prod
  have : UCompactlyGeneratedSpace.{max u v} (U × I) := uCompactlyGeneratedSpace_raise.{u, v} _
  have : UCompactlyGeneratedSpace.{max u v} A := uCompactlyGeneratedSpace_raise.{v, u} A
  have : UCompactlyGeneratedSpace.{max u v} (A ⊕ U × I) := inferInstance
  have : UCompactlyGeneratedSpace.{max u v} (ConePre U A) := inferInstance
  exact uCompactlyGeneratedSpace_of_coinduced (continuous_mk f) rfl

end ConeTop

end StableAdams.AlgebraicPermutativeCategories
