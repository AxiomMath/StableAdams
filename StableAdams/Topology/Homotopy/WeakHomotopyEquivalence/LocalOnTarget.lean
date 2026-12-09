module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOpenGluing
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct

@[expose] public section

/-!
# Weak homotopy equivalences are local on the target

For a continuous map `f : X → Y` and an open cover `𝒰` of `Y` closed under binary intersections:
if each restriction `f⁻¹(U) → U` (`StableAdams.SimplicialSpaceRealization.restrictPre f U`) is a weak homotopy
equivalence, then `f` is one (`isWeak_of_openCover`).

* `isWeak_restrict_union_card`: the finite case. A strong induction on finite subfamilies of `𝒰` uses
  the two-open gluing `StableAdams.SimplicialSpaceRealization.two_open_weak`. The intersection
  `U ∩ ⋃ S` is again a finite union of members of `𝒰` with no more members.
* `isWeak_of_openCover`: the general case. A cube `g : Iᵏ → Y` has compact image, which lies in a
  finite union `W` of members. The finite case makes `f⁻¹ W → W` a weak equivalence, and its cube
  lifting property (`clp_of_isWeak`) gives the lift for `f`.

No separation hypothesis is used. This is the topological local-to-global input of hypercover
descent; it is not itself a hypercover theorem.
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace StableAdams.EtaleHomotopyType

namespace LocalWeak

open StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.Serre

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Conjugation by homeomorphisms preserves weak equivalences. -/
lemma isWeak_of_conj {X' Y' : Type*} [TopologicalSpace X'] [TopologicalSpace Y'] (g : C(X, Y))
    (g' : C(X', Y')) (e₁ : X' ≃ₜ X) (e₂ : Y' ≃ₜ Y) (h : ∀ x, e₂ (g' x) = g (e₁ x))
    (hg : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g' := by
  have hc : g' = (e₂.symm : C(Y, Y')).comp (g.comp (e₁ : C(X', X))) := by
    ext x
    change g' x = e₂.symm (g (e₁ x))
    rw [← h, Homeomorph.symm_apply_apply]
  rw [hc]
  exact isWeak_comp (isWeak_of_homeomorph e₂.symm) (isWeak_comp hg (isWeak_of_homeomorph e₁))

/-- Restricting twice: `restrictPre (restrictPre f W) (val⁻¹ A)` is conjugate to
`restrictPre f A` for `A ⊆ W`. -/
lemma isWeak_restrict_restrict (f : C(X, Y)) {W A : Set Y} (hAW : A ⊆ W)
    (h : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f A)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (restrictPre (restrictPre f W) (Subtype.val ⁻¹' A : Set W)) := by
  let e₁ : (restrictPre f W) ⁻¹' (Subtype.val ⁻¹' A : Set W) ≃ₜ f ⁻¹' A :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, hAW x.2⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e₂ : (Subtype.val ⁻¹' A : Set W) ≃ₜ A :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, hAW y.2⟩, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isWeak_of_conj (restrictPre f A) _ e₁ e₂ (fun _ => rfl) h

lemma isWeak_restrict_empty (f : C(X, Y)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f (∅ : Set Y)) := by
  have hX : IsEmpty (f ⁻¹' (∅ : Set Y)) := ⟨fun x => x.2⟩
  have hY : IsEmpty (∅ : Set Y) := ⟨fun y => y.2⟩
  refine ⟨⟨fun a _ _ => ?_, fun b => ?_⟩, fun n x => isEmptyElim x⟩
  · induction a using ZerothHomotopy.rec with | mk a => exact isEmptyElim a
  · induction b using ZerothHomotopy.rec with | mk b => exact isEmptyElim b

variable (f : C(X, Y)) (𝒰 : Set (Set Y)) (hopen : ∀ U ∈ 𝒰, IsOpen U)
  (hint : ∀ U ∈ 𝒰, ∀ V ∈ 𝒰, U ∩ V ∈ 𝒰)
  (hw : ∀ U ∈ 𝒰, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f U))

include hopen hint hw in
/-- **The finite case**: `f` is a weak equivalence over every finite union of members. -/
theorem isWeak_restrict_union_card (n : ℕ) :
    ∀ (S : Finset (Set Y)), S.card ≤ n → (∀ U ∈ S, U ∈ 𝒰) →
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre f (⋃ U ∈ S, U)) := by
  classical
  induction n with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]
    have e : (⋃ U ∈ (∅ : Finset (Set Y)), U) = ∅ := by simp
    rw [e]
    exact isWeak_restrict_empty f
  | succ n ih =>
    intro S hS hS𝒰
    rcases S.eq_empty_or_nonempty with rfl | ⟨U, hU⟩
    · have e : (⋃ U ∈ (∅ : Finset (Set Y)), U) = ∅ := by simp
      rw [e]
      exact isWeak_restrict_empty f
    let S' := S.erase U
    have hS'card : S'.card ≤ n := by
      change (S.erase U).card ≤ n
      rw [Finset.card_erase_of_mem hU]
      omega
    have hS'𝒰 : ∀ V ∈ S', V ∈ 𝒰 := fun V hV => hS𝒰 V (Finset.mem_of_mem_erase hV)
    let S'' : Finset (Set Y) := S'.image (fun V => U ∩ V)
    have hS''card : S''.card ≤ n := Finset.card_image_le.trans hS'card
    have hS''𝒰 : ∀ V ∈ S'', V ∈ 𝒰 := by
      intro V hV
      obtain ⟨V', hV', rfl⟩ := Finset.mem_image.1 hV
      exact hint U (hS𝒰 U hU) V' (hS'𝒰 V' hV')
    let W : Set Y := ⋃ V ∈ S, V
    have hUW : U ⊆ W := fun y hy => mem_iUnion₂.2 ⟨U, hU, hy⟩
    have hS'W : (⋃ V ∈ S', V) ⊆ W := fun y hy => by
      obtain ⟨V, hV, hy⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨V, Finset.mem_of_mem_erase hV, hy⟩
    have hint' : U ∩ (⋃ V ∈ S', V) = ⋃ V ∈ S'', V := by
      ext y
      simp only [mem_inter_iff, mem_iUnion, exists_prop, S'', Finset.mem_image]
      constructor
      · rintro ⟨hyU, V, hV, hyV⟩
        exact ⟨U ∩ V, ⟨V, hV, rfl⟩, hyU, hyV⟩
      · rintro ⟨_, ⟨V, hV, rfl⟩, hyU, hyV⟩
        exact ⟨hyU, V, hV, hyV⟩
    have hcov : (Subtype.val ⁻¹' U : Set W) ∪ Subtype.val ⁻¹' (⋃ V ∈ S', V) = univ := by
      ext ⟨y, hy⟩
      simp only [mem_union, mem_preimage, mem_univ, iff_true]
      obtain ⟨V, hV, hyV⟩ := mem_iUnion₂.1 hy
      by_cases h : V = U
      · exact Or.inl (h ▸ hyV)
      · exact Or.inr (mem_iUnion₂.2 ⟨V, Finset.mem_erase.2 ⟨h, hV⟩, hyV⟩)
    have hopenS' : IsOpen (⋃ V ∈ S', V) := isOpen_biUnion fun V hV => hopen V (hS'𝒰 V hV)
    have hwA := isWeak_restrict_restrict f hUW (hw U (hS𝒰 U hU))
    have hwB := isWeak_restrict_restrict f hS'W (ih S' hS'card hS'𝒰)
    have hwAB : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (restrictPre (restrictPre f W)
        ((Subtype.val ⁻¹' U : Set W) ∩ Subtype.val ⁻¹' (⋃ V ∈ S', V))) := by
      rw [← preimage_inter]
      refine isWeak_restrict_restrict f (fun y hy => hUW hy.1) ?_
      rw [hint']
      exact ih S'' hS''card hS''𝒰
    exact two_open_weak (restrictPre f W) ((hopen U (hS𝒰 U hU)).preimage continuous_subtype_val)
      (hopenS'.preimage continuous_subtype_val) hcov hwA hwB hwAB

include hopen hint hw in
/-- **Weak homotopy equivalences are local on the target.** -/
theorem isWeak_of_openCover (hcov : ⋃₀ 𝒰 = univ) : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence f := by
  classical
  refine isWeak_of_clp fun k g a hga => ?_
  have hK : IsCompact (range g) := isCompact_range g.continuous
  have hsub : range g ⊆ ⋃ U : 𝒰, (U : Set Y) := by
    intro y _
    have : y ∈ ⋃₀ 𝒰 := by rw [hcov]; trivial
    obtain ⟨U, hU, hyU⟩ := this
    exact mem_iUnion.2 ⟨⟨U, hU⟩, hyU⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun U : 𝒰 => (U : Set Y)) (fun U => hopen U U.2) hsub
  let S : Finset (Set Y) := t.image Subtype.val
  let W : Set Y := ⋃ U ∈ S, U
  have hgW : ∀ s, g s ∈ W := fun s => by
    obtain ⟨U, hU, hyU⟩ := mem_iUnion₂.1 (ht ⟨s, rfl⟩)
    exact mem_iUnion₂.2 ⟨U, Finset.mem_image_of_mem _ hU, hyU⟩
  have hW := isWeak_restrict_union_card f 𝒰 hopen hint hw S.card S le_rfl (by
    intro U hU
    obtain ⟨U', -, rfl⟩ := Finset.mem_image.1 hU
    exact U'.2)
  let g' : C(Cube k, W) := ⟨fun s => ⟨g s, hgW s⟩, by fun_prop⟩
  let a' : C(cubeBoundary k, f ⁻¹' W) :=
    ⟨fun s => ⟨a s, show f (a s) ∈ W by rw [hga s]; exact hgW s⟩, by fun_prop⟩
  obtain ⟨h', H', hh'⟩ := clp_of_isWeak hW k g' a' (fun s => Subtype.ext (hga s))
  refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ : C(f ⁻¹' W, X)).comp h',
    (H'.compContinuousMap ⟨Subtype.val, continuous_subtype_val⟩).cast rfl rfl, fun s => ?_⟩
  change (h' s).1 = a s
  rw [hh' s]
  rfl

end LocalWeak

end StableAdams.EtaleHomotopyType
