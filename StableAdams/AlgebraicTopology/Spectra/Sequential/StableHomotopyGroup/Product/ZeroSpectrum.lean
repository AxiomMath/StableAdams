module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Functor
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic colimit, homotopy-group and zero-spectrum lemmas

* `colimMap_pair_bijective`: for `ℕ`-diagrams of abelian groups, a levelwise bijective pair of
  natural maps induces a bijective pair on colimits.
* `bijective_basedHomotopyGroupMap_pair`: if `(g₁, g₂) : Z → A × B` is a weak homotopy
  equivalence, then `x ↦ (g₁_* x, g₂_* x)` is a bijection `π_N Z → π_N A × π_N B`.
* `isZero_stableHomotopyGroup_of_isZero`: the stable homotopy groups of a zero spectrum vanish;
  `stableHomotopyGroupMap_eq_zero_of_factor`: a map factoring through a zero spectrum induces zero.
-/

open CategoryTheory Limits
open scoped Topology.Homotopy unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

open Spectrum PtSSet

/-! ### Colimits of `ℕ`-diagrams -/

lemma forget_pres : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
  preservesSmallestFilteredColimits_of_preservesFilteredColimits _

lemma colim_ι_map (D : ℕ ⥤ AddCommGrpCat.{u}) {k m : ℕ} (h : k ≤ m) (x : ToType (D.obj k)) :
    colimit.ι D m (D.map (homOfLE h) x) = colimit.ι D k x := by
  rw [← ConcreteCategory.comp_apply, colimit.w]

lemma colimMap_ι_apply {D D' : ℕ ⥤ AddCommGrpCat.{u}} (α : D ⟶ D') (k : ℕ)
    (x : ToType (D.obj k)) : colimMap α (colimit.ι D k x) = colimit.ι D' k (α.app k x) := by
  rw [← ConcreteCategory.comp_apply, ι_colimMap, ConcreteCategory.comp_apply]

lemma colim_exists_rep (D : ℕ ⥤ AddCommGrpCat.{u}) (x : ToType (colimit D)) :
    ∃ k y, colimit.ι D k y = x := by
  have := forget_pres.{u}
  exact Concrete.colimit_exists_rep D x

lemma colim_ι_eq_zero (D : ℕ ⥤ AddCommGrpCat.{u}) {k : ℕ} (x : ToType (D.obj k))
    (hx : colimit.ι D k x = 0) : ∃ m, ∃ h : k ≤ m, D.map (homOfLE h) x = 0 := by
  have := forget_pres.{u}
  obtain ⟨m, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq D x (0 : ToType (D.obj k))
    (hx.trans (map_zero (colimit.ι D k).hom).symm)
  have : f = g := Subsingleton.elim _ _
  subst this
  exact ⟨m, leOfHom f, by rw [show homOfLE (leOfHom f) = f from rfl, hfg, map_zero]⟩

/-- A levelwise bijective pair of natural maps of `ℕ`-diagrams induces a bijective pair on
colimits. -/
theorem colimMap_pair_bijective {D D₁ D₂ : ℕ ⥤ AddCommGrpCat.{u}} (α : D ⟶ D₁) (β : D ⟶ D₂)
    (h : ∀ k, Function.Bijective (fun x : ToType (D.obj k) => (α.app k x, β.app k x))) :
    Function.Bijective (fun x : ToType (colimit D) => (colimMap α x, colimMap β x)) := by
  constructor
  · change Function.Injective ((colimMap α).hom.prod (colimMap β).hom)
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨k, z, rfl⟩ := colim_exists_rep D w
    have h1 : colimit.ι D₁ k (α.app k z) = 0 := by
      rw [← colimMap_ι_apply]; exact congrArg Prod.fst hw
    have h2 : colimit.ι D₂ k (β.app k z) = 0 := by
      rw [← colimMap_ι_apply]; exact congrArg Prod.snd hw
    obtain ⟨m₁, hm₁, e₁⟩ := colim_ι_eq_zero D₁ _ h1
    obtain ⟨m₂, hm₂, e₂⟩ := colim_ι_eq_zero D₂ _ h2
    let m := max m₁ m₂
    have hk : k ≤ m := hm₁.trans (le_max_left _ _)
    have a1 : α.app m (D.map (homOfLE hk) z) = 0 := by
      rw [← ConcreteCategory.comp_apply, α.naturality, ConcreteCategory.comp_apply,
        show homOfLE hk = homOfLE hm₁ ≫ homOfLE (le_max_left m₁ m₂) from rfl, D₁.map_comp,
        ConcreteCategory.comp_apply, e₁, map_zero]
    have a2 : β.app m (D.map (homOfLE hk) z) = 0 := by
      rw [← ConcreteCategory.comp_apply, β.naturality, ConcreteCategory.comp_apply,
        show homOfLE hk = homOfLE hm₂ ≫ homOfLE (le_max_right m₁ m₂) from rfl, D₂.map_comp,
        ConcreteCategory.comp_apply, e₂, map_zero]
    have z0 : D.map (homOfLE hk) z = 0 :=
      (h m).1 (show (_, _) = (α.app m 0, β.app m 0) by rw [a1, a2, map_zero, map_zero])
    rw [← colim_ι_map D hk, z0, map_zero]
  · rintro ⟨a, b⟩
    obtain ⟨k₁, x₁, rfl⟩ := colim_exists_rep D₁ a
    obtain ⟨k₂, x₂, rfl⟩ := colim_exists_rep D₂ b
    let m := max k₁ k₂
    obtain ⟨z, hz⟩ := (h m).2 (D₁.map (homOfLE (le_max_left k₁ k₂)) x₁,
      D₂.map (homOfLE (le_max_right k₁ k₂)) x₂)
    refine ⟨colimit.ι D m z, ?_⟩
    simp only [colimMap_ι_apply]
    rw [show α.app m z = _ from congrArg Prod.fst hz, show β.app m z = _ from congrArg Prod.snd hz,
      colim_ι_map, colim_ι_map]

/-! ### Homotopy groups of a weak equivalence into a product -/

section Top

variable {Z A B : Type*} [TopologicalSpace Z] [TopologicalSpace A] [TopologicalSpace B]

lemma basedHomotopyGroupMap_mk {N : Type*} (g : C(Z, A)) {z : Z} {a : A} (hg : g z = a)
    (p : Ω^ N Z z) : basedHomotopyGroupMap g hg (Quotient.mk _ p) =
      Quotient.mk _ (basedLoopMap g hg p) := rfl

/-- If `(g₁, g₂) : Z → A × B` is a weak homotopy equivalence, then
`x ↦ (g₁_* x, g₂_* x) : π_{n+1}(Z, z) → π_{n+1}(A, a) × π_{n+1}(B, b)` is bijective. -/
theorem bijective_basedHomotopyGroupMap_pair (n : ℕ) (g₁ : C(Z, A)) (g₂ : C(Z, B)) {z : Z}
    {a : A} {b : B} (h₁ : g₁ z = a) (h₂ : g₂ z = b)
    (hw : IsWeakHomotopyEquivalence (g₁.prodMk g₂)) :
    Function.Bijective (fun x : HomotopyGroup (Fin (n + 1)) Z z =>
      (basedHomotopyGroupMap g₁ h₁ x, basedHomotopyGroupMap g₂ h₂ x)) := by
  subst h₁ h₂
  have hb := hw.2 n z
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn with | h p => ?_
    induction y using Quotient.inductionOn with | h p' => ?_
    have e1 : GenLoop.Homotopic (basedLoopMap g₁ rfl p) (basedLoopMap g₁ rfl p') :=
      Quotient.exact (congrArg Prod.fst hxy)
    have e2 : GenLoop.Homotopic (basedLoopMap g₂ rfl p) (basedLoopMap g₂ rfl p') :=
      Quotient.exact (congrArg Prod.snd hxy)
    have e := homotopic_loopPair e1 e2
    apply hb.1
    apply Quotient.sound
    have q1 : genLoopMap (g₁.prodMk g₂) z p = loopPair (basedLoopMap g₁ rfl p)
        (basedLoopMap g₂ rfl p) := Subtype.ext rfl
    have q2 : genLoopMap (g₁.prodMk g₂) z p' = loopPair (basedLoopMap g₁ rfl p')
        (basedLoopMap g₂ rfl p') := Subtype.ext rfl
    rw [q1, q2]
    exact e
  · rintro ⟨x₁, x₂⟩
    induction x₁ using Quotient.inductionOn with | h p => ?_
    induction x₂ using Quotient.inductionOn with | h q => ?_
    obtain ⟨y, hy⟩ := hb.2 (Quotient.mk _ (loopPair p q))
    induction y using Quotient.inductionOn with | h r => ?_
    have hr : GenLoop.Homotopic (genLoopMap (g₁.prodMk g₂) z r) (loopPair p q) := Quotient.exact hy
    refine ⟨Quotient.mk _ r, Prod.ext ?_ ?_⟩
    · apply Quotient.sound
      have := homotopic_comp (ContinuousMap.fst) hr
      have q1 : genLoopMap ContinuousMap.fst ((g₁.prodMk g₂) z) (genLoopMap (g₁.prodMk g₂) z r) =
          basedLoopMap g₁ rfl r := Subtype.ext rfl
      have q2 : genLoopMap ContinuousMap.fst ((g₁.prodMk g₂) z) (loopPair p q) = p :=
        Subtype.ext rfl
      rw [q1, q2] at this
      exact this
    · apply Quotient.sound
      have := homotopic_comp (ContinuousMap.snd) hr
      have q1 : genLoopMap ContinuousMap.snd ((g₁.prodMk g₂) z) (genLoopMap (g₁.prodMk g₂) z r) =
          basedLoopMap g₂ rfl r := Subtype.ext rfl
      have q2 : genLoopMap ContinuousMap.snd ((g₁.prodMk g₂) z) (loopPair p q) = q :=
        Subtype.ext rfl
      rw [q1, q2] at this
      exact this

end Top

/-! ### Zero spectra -/

lemma subsingleton_homotopyGroup {X : Type*} [TopologicalSpace X] [Subsingleton X] {N : Type*}
    (x : X) : Subsingleton (HomotopyGroup N X x) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  have : p = q := Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
  rw [this]

lemma isZero_stableHomotopyGroup_zero (q : ℤ) :
    IsZero (Spectrum.zero.{u}.stableHomotopyGroup q) := by
  have hz : ∀ k, IsZero ((Spectrum.zero.{u}.stableDiagram q).obj k) := by
    intro k
    have : Subsingleton (SSet.toTop.obj (toSSet.obj (Spectrum.zero.{u}.E (stableN0 q + k)))) :=
      subsingleton_real _ (fun K => (inferInstance : Subsingleton PUnit.{u + 1}))
    have h0 := subsingleton_homotopyGroup (N := Fin (stableS0 q + k + 2))
      (Spectrum.zero.{u}.rb (stableN0 q + k))
    have h1 : Subsingleton (Additive (HomotopyGroup (Fin (stableS0 q + k + 2))
      (SSet.toTop.obj (toSSet.obj (Spectrum.zero.{u}.E (stableN0 q + k))))
      (Spectrum.zero.{u}.rb (stableN0 q + k)))) := h0
    exact @AddCommGrpCat.isZero_of_subsingleton _ h1
  rw [IsZero.iff_id_eq_zero]
  exact colimit.hom_ext fun k => (hz k).eq_of_src _ _

/-- The stable homotopy groups of a zero spectrum vanish. -/
theorem isZero_stableHomotopyGroup_of_isZero {Z : Spectrum.{u}} (hZ : IsZero Z) (q : ℤ) :
    IsZero (Z.stableHomotopyGroup q) := by
  let e : Z ≅ Spectrum.zero.{u} := hZ.iso Spectrum.isZero_zero
  exact (isZero_stableHomotopyGroup_zero q).of_iso ((stableFunctor q).mapIso e)

lemma subsingleton_stableHomotopyGroup_of_isZero {Z : Spectrum.{u}} (hZ : IsZero Z) (q : ℤ) :
    Subsingleton (ToType (Z.stableHomotopyGroup q)) :=
  AddCommGrpCat.subsingleton_of_isZero (isZero_stableHomotopyGroup_of_isZero hZ q)

/-- A map factoring through a zero spectrum induces the zero map on stable homotopy groups. -/
theorem stableHomotopyGroupMap_eq_zero_of_factor {E F Z : Spectrum.{u}} (hZ : IsZero Z) (a : E ⟶ Z)
    (b : Z ⟶ F) (q : ℤ) : stableHomotopyGroupMap (a ≫ b) q = 0 := by
  rw [stableHomotopyGroupMap_comp, (isZero_stableHomotopyGroup_of_isZero hZ q).eq_of_src (stableHomotopyGroupMap b q) 0,
    Limits.comp_zero]

/-- A map out of or into a zero spectrum: `E` is stably weakly zero iff `E → 0` is stable weak,
iff all stable groups of `E` vanish. -/
theorem isStableWeakEquivalence_toZero_iff (E : Spectrum.{u}) :
    IsStableWeakEquivalence (Spectrum.toZero E) ↔ ∀ q, IsZero (E.stableHomotopyGroup q) := by
  constructor
  · intro h q
    have := h q
    exact (isZero_stableHomotopyGroup_zero q).of_iso (asIso (stableHomotopyGroupMap (Spectrum.toZero E) q))
  · intro h q
    exact ⟨⟨0, (h q).eq_of_src _ _, (isZero_stableHomotopyGroup_zero q).eq_of_src _ _⟩⟩

end StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts
