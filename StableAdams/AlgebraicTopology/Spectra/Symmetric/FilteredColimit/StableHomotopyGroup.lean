/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitMapHomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.SequentialStableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.PointedKanHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable groups commute with filtered colimits of level-Kan `Ω`-spectra

For a small filtered category `J` and `D : J ⥤ SymmetricSpectrum` of level-Kan `Ω`-spectra (for
instance local, i.e. `J_p`-fibrant, spectra):

* **`isColimit_piSeq_colimit`**: `π_q^{seq} U(colim D)` is the colimit of `π_q^{seq} U(D j)` with the
  actual coprojections, for every `q : ℤ` (stage representatives and stage equalities from
  `gen_colim_stage_rep`, `gen_colim_stage_eq`).
-/

open CategoryTheory Limits Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.LevelToStableHomotopyGroup StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi

attribute [-instance] CategoryTheory.catToReflQuiver

variable {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ SymmetricSpectrum)
  (hD : ∀ j, IsLevelKan (D.obj j) ∧ IsOmegaSpectrum (D.obj j))

lemma genHπMap_ι_comparison (n m : ℕ) (j : J) (w : hπ m (rp ((Lv n).obj (D.obj j)))) :
    hπMap m (rmap (preservesColimitIso (Lv n) D).hom) (hπMap m (rmap ((Lv n).map (colimit.ι D j))) w) =
      hπMap m (rmap (colimit.ι (D ⋙ Lv n) j)) w := by
  rw [← hπMap_comp, ← rmap_comp, ι_preservesColimitIso_hom]

include hD in
/-- **Stage representatives**, filtered `J`. -/
theorem gen_colim_stage_rep (q : ℤ) (x : (forgetSeq.obj (colimit D)).stableHomotopyGroup q) :
    ∃ j, ∃ y : (forgetSeq.obj (D.obj j)).stableHomotopyGroup q,
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D j)) q y = x := by
  have hC := colimit_levelKan_omega D hD
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, orderedDegree n m = q :=
    ⟨(-q).toNat, (q + (-q).toNat).toNat, by simp [orderedDegree]; omega⟩
  obtain ⟨z, rfl⟩ := (levelToOrdered_bijective hC.2 n m).2 x
  have : ∀ j, SSet.KanComplex (PtSSet.toSSet.obj ((D ⋙ Lv n).obj j)) := fun j =>
    kanComplex_of_isLevelKan (hD j).1 n
  obtain ⟨j, w, hw⟩ := gen_stage_rep (D ⋙ Lv n) m (hπMap m (rmap (preservesColimitIso (Lv n) D).hom) z)
  have inj : Function.Injective (hπMap m (rmap (preservesColimitIso (Lv n) D).hom)) := by
    intro a b hab
    have e : ∀ c, hπMap m (rmap (preservesColimitIso (Lv n) D).inv)
        (hπMap m (rmap (preservesColimitIso (Lv n) D).hom) c) = c := by
      intro c
      rw [← hπMap_comp, ← rmap_comp, Iso.hom_inv_id, rmap_id0, hπMap_id]
    rw [← e a, ← e b, hab]
  have e1 : hπMap m (rmap ((Lv n).map (colimit.ι D j))) w = z :=
    inj ((genHπMap_ι_comparison D n m j w).trans hw)
  exact ⟨j, levelToOrdered (forgetSeq.obj (D.obj j)) n m w,
    (levelToOrdered_natural (forgetSeq.map (colimit.ι D j)) n m w).trans
      (congrArg (levelToOrdered (forgetSeq.obj (colimit D)) n m)
        ((lev_eq_hπMap (colimit.ι D j) n m w).trans e1))⟩

include hD in
/-- **Stage equality**, filtered `J`. -/
theorem gen_colim_stage_eq (q : ℤ) (j : J) (y y' : (forgetSeq.obj (D.obj j)).stableHomotopyGroup q)
    (h : Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D j)) q y =
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D j)) q y') :
    ∃ k, ∃ u : j ⟶ k, Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map u)) q y =
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map u)) q y' := by
  have hC := colimit_levelKan_omega D hD
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, orderedDegree n m = q :=
    ⟨(-q).toNat, (q + (-q).toNat).toNat, by simp [orderedDegree]; omega⟩
  obtain ⟨w, rfl⟩ := (levelToOrdered_bijective (hD j).2 n m).2 y
  obtain ⟨w', rfl⟩ := (levelToOrdered_bijective (hD j).2 n m).2 y'
  rw [levelToOrdered_natural, levelToOrdered_natural] at h
  have h1 := (levelToOrdered_bijective hC.2 n m).1 h
  rw [lev_eq_hπMap, lev_eq_hπMap] at h1
  have h2' := congrArg (hπMap m (rmap (preservesColimitIso (Lv n) D).hom)) h1
  have h2 : hπMap m (rmap (colimit.ι (D ⋙ Lv n) j)) w = hπMap m (rmap (colimit.ι (D ⋙ Lv n) j)) w' :=
    (genHπMap_ι_comparison D n m j w).symm.trans (h2'.trans (genHπMap_ι_comparison D n m j w'))
  have : ∀ j, SSet.KanComplex (PtSSet.toSSet.obj ((D ⋙ Lv n).obj j)) := fun j =>
    kanComplex_of_isLevelKan (hD j).1 n
  obtain ⟨k, u, hk⟩ := gen_stage_eq (D ⋙ Lv n) m w w' h2
  exact ⟨k, u, (levelToOrdered_natural (forgetSeq.map (D.map u)) n m w).trans
    (Eq.trans (congrArg (levelToOrdered (forgetSeq.obj (D.obj k)) n m)
      ((lev_eq_hπMap (D.map u) n m w).trans (hk.trans (lev_eq_hπMap (D.map u) n m w').symm)))
    (levelToOrdered_natural (forgetSeq.map (D.map u)) n m w').symm)⟩

include hD in
/-- **Stable groups commute with filtered colimits of level-Kan `Ω`-spectra.** -/
noncomputable def isColimit_piSeq_colimit (q : ℤ) :
    IsColimit ((piSeq q).mapCocone (colimit.cocone D)) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{0}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  suffices hb : Function.Bijective
      ((colimit.isColimit (D ⋙ piSeq q)).desc ((piSeq q).mapCocone (colimit.cocone D))) by
    have : IsIso ((colimit.isColimit (D ⋙ piSeq q)).desc ((piSeq q).mapCocone (colimit.cocone D))) :=
      (ConcreteCategory.isIso_iff_bijective _).2 hb
    exact IsColimit.ofPointIso (colimit.isColimit (D ⋙ piSeq q))
  have hdesc : ∀ j (y : (D ⋙ piSeq q).obj j),
      ((colimit.isColimit (D ⋙ piSeq q)).desc ((piSeq q).mapCocone (colimit.cocone D)))
        (colimit.ι (D ⋙ piSeq q) j y) = Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D j)) q y := by
    intro j y
    have := (colimit.isColimit (D ⋙ piSeq q)).fac ((piSeq q).mapCocone (colimit.cocone D)) j
    exact congrArg (fun f => (ConcreteCategory.hom f) y) this
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep (D ⋙ piSeq q) a
    rw [hdesc] at ha
    obtain ⟨k, u, hk⟩ := gen_colim_stage_eq D hD q j y 0 (ha.trans (map_zero _).symm)
    rw [map_zero] at hk
    have hw := congrArg (fun f => (ConcreteCategory.hom f) y) (colimit.w (D ⋙ piSeq q) u)
    simp only [ConcreteCategory.comp_apply] at hw
    rw [← hw]
    change (colimit.ι (D ⋙ piSeq q) k) (Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map u)) q y) = 0
    rw [hk]
    exact (colimit.ι (D ⋙ piSeq q) k).hom.map_zero
  · intro x
    obtain ⟨j, y, rfl⟩ := gen_colim_stage_rep D hD q x
    exact ⟨colimit.ι (D ⋙ piSeq q) j y, hdesc j y⟩

end StableAdams.PLocalPicardGroup.LocalSphere
