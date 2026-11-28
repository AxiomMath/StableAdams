/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.CellularReplacement
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.CellularReplacementColimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.HomotopyInvariance
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FiberCriterion
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-local equivalences are closed under all small filtered colimits

The stable generating trivial cofibrations `J = J₀ ∪ {c_n □ (∂Δ[m]₊ → Δ[m]₊)}` and their `p`-local
enlargement `J_p` are presented as single families `arrJ`, `arrJpAll` (`ofHoms_arrJ`,
`ofHoms_arrJpAll`). The sources of `arrJpAll` are finitely presentable (`srcJp_fp`, from
`genJp_isFinitelyPresentable`). With the `ω`-step cellular replacement `Q (arrJpAll p)`:

* **`WJp_colimMap_filtered`**: for every small filtered `K` and `f : D ⟶ D'` in
  `K ⥤ SymmetricSpectrum` such that every `f.app k` is a `p`-local equivalence, `colimMap f` is a
  `p`-local equivalence.
-/

open CategoryTheory Limits MorphismProperty Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.FilteredStable

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

/-- The index type of `J`. -/
abbrev IJ := (ℕ × Σ m : ℕ, Fin (m + 2)) ⊕ (ℕ × ℕ)

/-- Sources of `J`. -/
def srcJ : IJ → SymmetricSpectrum :=
  Sum.elim (fun p => (freeSpectrum p.1).obj (plus.obj (SSet.horn.{0} (p.2.1 + 1) p.2.2 : SSet.{0})))
    (fun p => (Functor.PushoutObjObj.ofHasPushout spTensor (cn p.1) (bdryPlus p.2)).pt)

/-- Targets of `J`. -/
def tgtJ : IJ → SymmetricSpectrum :=
  Sum.elim (fun p => (freeSpectrum p.1).obj (plus.obj Δ[p.2.1 + 1]))
    (fun p => (spTensor.obj (Cyl (lam p.1))).obj (plus.obj Δ[p.2]))

/-- `J` as a single family. -/
def arrJ : ∀ i, srcJ i ⟶ tgtJ i :=
  Sum.rec (motive := fun i => srcJ i ⟶ tgtJ i) (fun p => arrJ0 p) (fun p => arrJc p)

theorem ofHoms_arrJ : ofHoms arrJ = genJ := by
  ext X Y g
  constructor
  · rintro ⟨i⟩
    rcases i with p | p
    · exact Or.inl (ofHoms.mk p)
    · exact Or.inr (ofHoms.mk p)
  · rintro (h | h)
    · change ofHoms arrJ0 g at h
      cases h with | mk p => exact ofHoms.mk (Sum.inl p)
    · cases h with | mk p => exact ofHoms.mk (Sum.inr p)

lemma colimMap_u_square {K : Type} [SmallCategory K] {D D' : K ⥤ SymmetricSpectrum}
    {F : SymmetricSpectrum ⥤ SymmetricSpectrum} (v : 𝟭 _ ⟶ F) (f : D ⟶ D') :
    colimMap f ≫ colimMap (Functor.whiskerLeft D' v) =
      colimMap (Functor.whiskerLeft D v) ≫ colimMap (Functor.whiskerRight f F) := by
  apply colimit.hom_ext
  intro k
  simp only [ι_colimMap_assoc, ι_colimMap, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  exact (v.naturality (f.app k))

/-! ### The `p`-local generators -/

section Local

variable (p : ℕ)

/-- The index type of `J_p`. -/
abbrev IJp := IJ ⊕ JpIdx p

/-- Sources of `J_p`. -/
def srcJp : IJp p → SymmetricSpectrum :=
  Sum.elim srcJ (fun q => (Functor.PushoutObjObj.ofHasPushout spTensor
    (cylIncl ((freeSpectrum q.1).map (dPoly q.2.2.1 q.2.2.2.1))) (bdryPlus q.2.1)).pt)

/-- Targets of `J_p`. -/
def tgtJp : IJp p → SymmetricSpectrum :=
  Sum.elim tgtJ (fun q => (spTensor.obj (Cyl ((freeSpectrum q.1).map (dPoly q.2.2.1 q.2.2.2.1)))).obj
    (plus.obj Δ[q.2.1]))

/-- `J_p` as a single family. -/
def arrJpAll : ∀ i, srcJp p i ⟶ tgtJp p i :=
  Sum.rec (motive := fun i => srcJp p i ⟶ tgtJp p i) arrJ (fun q => arrJp p q)

theorem ofHoms_arrJpAll : ofHoms (arrJpAll p) = genJp p := by
  ext X Y g
  constructor
  · rintro ⟨i⟩
    rcases i with i | q
    · exact Or.inl (ofHoms_arrJ ▸ ofHoms.mk i)
    · exact Or.inr (ofHoms.mk q)
  · rintro (h | h)
    · rw [← ofHoms_arrJ] at h
      cases h with | mk i => exact ofHoms.mk (Sum.inl i)
    · cases h with | mk q => exact ofHoms.mk (Sum.inr q)

instance srcJp_fp (i : IJp p) : IsFinitelyPresentable.{0} (srcJp p i) :=
  (genJp_isFinitelyPresentable p (f := arrJpAll p i) (ofHoms_arrJpAll p ▸ ofHoms.mk i)).1

theorem uJp_WJp (X : SymmetricSpectrum) : WJp p ((u (arrJpAll p)).app X) :=
  llp_rlp_genJp_le_WJp p _ (by have h := u_llp (arrJpAll p) X; rw [ofHoms_arrJpAll] at h; exact h)

theorem QJp_rlp (X : SymmetricSpectrum) : (Jp p).rlp (terminal.from ((Q (arrJpAll p)).obj X)) := by
  have h := Q_rlp (arrJpAll p) X; rw [ofHoms_arrJpAll] at h; exact h

/-- **`p`-local equivalences are closed under all small filtered colimits.** -/
theorem WJp_colimMap_filtered {K : Type} [SmallCategory K] [IsFiltered K] {D D' : K ⥤ SymmetricSpectrum}
    (f : D ⟶ D') (hw : ∀ k, WJp p (f.app k)) : WJp p (colimMap f) := by
  have hQf : ∀ k, levelW ((Q (arrJpAll p)).map (f.app k)) := fun k => by
    have h1 : WJp p ((u (arrJpAll p)).app (D.obj k) ≫ (Q (arrJpAll p)).map (f.app k)) := by
      rw [← (u (arrJpAll p)).naturality (f.app k)]
      exact (WJp p).comp_mem _ _ (hw k) (uJp_WJp p _)
    exact levelW_of_WJp_of_rlp_terminal p _ ((WJp p).of_precomp _ _ (uJp_WJp p _) h1)
      (QJp_rlp p _) (QJp_rlp p _)
  have hc := colimMap_WJp_filtered_gen (Functor.whiskerRight f (Q (arrJpAll p))) p hQf
  have hD := llp_rlp_genJp_le_WJp p _
    (by have h := colimMap_u_llp (arrJpAll p) D; rw [ofHoms_arrJpAll] at h; exact h)
  have hD' := llp_rlp_genJp_le_WJp p _
    (by have h := colimMap_u_llp (arrJpAll p) D'; rw [ofHoms_arrJpAll] at h; exact h)
  refine (WJp p).of_postcomp _ _ hD' ?_
  rw [colimMap_u_square (u (arrJpAll p)) f]
  exact (WJp p).comp_mem _ _ hD hc

end Local

end StableAdams.PLocalPicardGroup.FilteredStable
