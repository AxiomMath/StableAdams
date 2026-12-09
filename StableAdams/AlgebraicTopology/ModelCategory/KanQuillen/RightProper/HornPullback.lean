module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.Existence
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TrivialOverSimplex
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pulling a horn back along a Kan fibration

For a Kan fibration `π : E → Δ[m+1]` and a horn `Λ ⊆ Δ[m+1]`, the inclusion `E ×_Δ Λ → E` is a weak equivalence:
factor `π` as a trivial fibration `r : E → E'` followed by a minimal fibration, which over a simplex is a product
`F × Δ[m+1]`; the pullback of the horn to `E'` is `F × Λ → F × Δ`, anodyne, and two-out-of-three along `r`.

Support for `simplicial-right-properness` (gamma-spaces section; provenance: topology-classification).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace RightProper

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- Products with a fixed object are pullbacks of the base. -/
lemma isPullback_whiskerLeft_snd (F : SSet.{u}) {A B : SSet.{u}} (ι : A ⟶ B) :
    IsPullback (F ◁ ι) (snd F A) (snd F B) ι := by
  refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.fst ≫ fst F B) s.snd) (fun s => ?_)
    (fun s => by simp) (fun s m h₁ h₂ => ?_)⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc]
      exact s.condition.symm
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, ← h₁, Category.assoc, whiskerLeft_fst]
    · rw [lift_snd, ← h₂]

/-- **The horn lemma.** -/
theorem weak_of_isPullback_horn {m : ℕ} (k : Fin (m + 2)) {E W : SSet.{u}} (π : E ⟶ Δ[m + 1]) [Fibration π]
    {t : W ⟶ E} {πΛ : W ⟶ (Λ[m + 1, k] : SSet.{u})} (h : IsPullback t πΛ π Λ[m + 1, k].ι) :
    SSetW.IsWeakEquivalence t := by
  obtain ⟨E', r, p', hrp, hmin, hr⟩ := MinimalFibration.factorization π
  obtain ⟨e, he⟩ := MinimalFibration.trivial_over_stdSimplex p'
  -- the pullback of the horn to `E'`
  let P := pullback p' Λ[m + 1, k].ι
  let ℓ : W ⟶ P := pullback.lift (t ≫ r) πΛ (by rw [Category.assoc, hrp, h.w])
  have hleft : IsPullback ℓ t (pullback.fst p' Λ[m + 1, k].ι) r := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p' Λ[m + 1, k].ι).flip
    rw [pullback.lift_snd, hrp]
    exact h.flip
  have hℓ : I.rlp ℓ := I.rlp.of_isPullback hleft.flip hr
  -- `P → E'` is `F × Λ → F × Δ` up to isomorphism
  have hsq : IsPullback ((fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ e.inv) (snd (fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) _) p' Λ[m + 1, k].ι := by
    have := isPullback_whiskerLeft_snd (fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) Λ[m + 1, k].ι
    refine IsPullback.of_iso this (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
    simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rw [Iso.eq_inv_comp]
    exact he
  have hfst : pullback.fst p' Λ[m + 1, k].ι =
      (hsq.isoPullback).inv ≫ ((fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ◁ Λ[m + 1, k].ι ≫ e.inv) := by
    rw [IsPullback.isoPullback_inv_fst]
  have hw₁ : SSetW.IsWeakEquivalence ((fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}) ◁ Λ[m + 1, k].ι) :=
    anodyneExtensions_le_weakEquivalences _ ((anodyneExtensions.horn_ι k).whiskerLeft (fibre p' (stdSimplex.obj₀Equiv.symm 0) : SSet.{u}))
  have hwfst : SSetW.IsWeakEquivalence (pullback.fst p' Λ[m + 1, k].ι) := by
    rw [hfst]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (hw₁.comp (SSetW.isWeakEquivalence_of_isIso _))
  have hcomp : t ≫ r = ℓ ≫ pullback.fst p' Λ[m + 1, k].ι := (pullback.lift_fst _ _ _).symm
  have hw : SSetW.IsWeakEquivalence (t ≫ r) := by
    rw [hcomp]
    exact (rlp_I_le_weakEquivalences _ hℓ).comp hwfst
  exact SSetW.IsWeakEquivalence.of_comp_left (rlp_I_le_weakEquivalences _ hr) hw

end RightProper

end StableAdams.SectionedFibrationClassification
