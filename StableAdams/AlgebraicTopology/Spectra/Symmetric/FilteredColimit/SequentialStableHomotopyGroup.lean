/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Order.Ring.Star
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.SimplicialLoopTowerIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitMapHomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.LevelToStable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable groups of a sequential colimit of level-Kan `Ω`-spectra

For a sequence `D : ℕ ⥤ SymmetricSpectrum` of level-Kan `Ω`-spectra (its colimit is again one,
`colimit_levelKan_omega`), and every `q : ℤ`:

* **`colim_stage_rep`**: every class of `π_q^{seq} U(colim D)` is the image of a class at some stage;
* **`colim_stage_eq`**: two classes at a stage with equal images agree at a later stage.

Proof: on `Ω`-spectra the ordered level maps `levelToOrdered` are bijective; at a level the colimit
is the colimit of the levels (`preservesColimitIso` for `Lv n`), and the realized homotopy groups of a
sequential colimit of Kan complexes have stage representatives and stage equalities
(`StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.exists_stage_rep`, `exists_stage_eq`).
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.LevelToStableHomotopyGroup StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
open StableAdams.ConnectiveComplexKTheory.SymStab.TowerPi

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The level map of `U f` is the realized level map. -/
lemma lev_eq_hπMap {W W' : SymmetricSpectrum} (f : W ⟶ W') (n m : ℕ)
    (y : HomotopyGroup (Fin m) |PtSSet.toSSet.obj ((forgetSeq.obj W).E n)| ((forgetSeq.obj W).rb n)) :
    lev (forgetSeq.map f) n m y = hπMap m (rmap ((Lv n).map f)) y := by
  induction y using Quotient.inductionOn with | h q => rfl

variable (D : ℕ ⥤ SymmetricSpectrum) (hD : ∀ k, IsLevelKan (D.obj k) ∧ IsOmegaSpectrum (D.obj k))

/-- Through the colimit comparison at level `n`, the coprojection of `D` is that of `D ⋙ Lv n`. -/
lemma hπMap_ι_comparison (n m j : ℕ) (w : hπ m (rp ((Lv n).obj (D.obj j)))) :
    hπMap m (rmap (preservesColimitIso (Lv n) D).hom) (hπMap m (rmap ((Lv n).map (colimit.ι D j))) w) =
      hπMap m (rmap (colimit.ι (D ⋙ Lv n) j)) w := by
  rw [← hπMap_comp, ← rmap_comp, ι_preservesColimitIso_hom]

include hD in
/-- **Stage representatives.** -/
theorem colim_stage_rep (q : ℤ) (x : (forgetSeq.obj (colimit D)).stableHomotopyGroup q) :
    ∃ k, ∃ y : (forgetSeq.obj (D.obj k)).stableHomotopyGroup q,
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q y = x := by
  have hC := colimit_levelKan_omega D hD
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, orderedDegree n m = q :=
    ⟨(-q).toNat, (q + (-q).toNat).toNat, by simp [orderedDegree]; omega⟩
  obtain ⟨z, rfl⟩ := (levelToOrdered_bijective hC.2 n m).2 x
  have : ∀ j, SSet.KanComplex (PtSSet.toSSet.obj ((D ⋙ Lv n).obj j)) := fun j =>
    kanComplex_of_isLevelKan (hD j).1 n
  obtain ⟨j, w, hw⟩ := exists_stage_rep m (D ⋙ Lv n) (hπMap m (rmap (preservesColimitIso (Lv n) D).hom) z)
  have inj : Function.Injective (hπMap m (rmap (preservesColimitIso (Lv n) D).hom)) := by
    intro a b hab
    have e : ∀ c, hπMap m (rmap (preservesColimitIso (Lv n) D).inv)
        (hπMap m (rmap (preservesColimitIso (Lv n) D).hom) c) = c := by
      intro c
      rw [← hπMap_comp, ← rmap_comp, Iso.hom_inv_id, rmap_id0, hπMap_id]
    rw [← e a, ← e b, hab]
  have e1 : hπMap m (rmap ((Lv n).map (colimit.ι D j))) w = z :=
    inj ((hπMap_ι_comparison D n m j w).trans hw)
  exact ⟨j, levelToOrdered (forgetSeq.obj (D.obj j)) n m w,
    (levelToOrdered_natural (forgetSeq.map (colimit.ι D j)) n m w).trans
      (congrArg (levelToOrdered (forgetSeq.obj (colimit D)) n m)
        ((lev_eq_hπMap (colimit.ι D j) n m w).trans e1))⟩

include hD in
/-- **Stage equality.** -/
theorem colim_stage_eq (q : ℤ) (k : ℕ) (y y' : (forgetSeq.obj (D.obj k)).stableHomotopyGroup q)
    (h : Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q y =
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q y') :
    ∃ j, ∃ hkj : k ≤ j, Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map (homOfLE hkj))) q y =
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map (homOfLE hkj))) q y' := by
  have hC := colimit_levelKan_omega D hD
  obtain ⟨n, m, rfl⟩ : ∃ n m : ℕ, orderedDegree n m = q :=
    ⟨(-q).toNat, (q + (-q).toNat).toNat, by simp [orderedDegree]; omega⟩
  obtain ⟨w, rfl⟩ := (levelToOrdered_bijective (hD k).2 n m).2 y
  obtain ⟨w', rfl⟩ := (levelToOrdered_bijective (hD k).2 n m).2 y'
  rw [levelToOrdered_natural, levelToOrdered_natural] at h
  have h1 := (levelToOrdered_bijective hC.2 n m).1 h
  rw [lev_eq_hπMap, lev_eq_hπMap] at h1
  have h2' := congrArg (hπMap m (rmap (preservesColimitIso (Lv n) D).hom)) h1
  have h2 : hπMap m (rmap (colimit.ι (D ⋙ Lv n) k)) w = hπMap m (rmap (colimit.ι (D ⋙ Lv n) k)) w' :=
    (hπMap_ι_comparison D n m k w).symm.trans (h2'.trans (hπMap_ι_comparison D n m k w'))
  have : ∀ j, SSet.KanComplex (PtSSet.toSSet.obj ((D ⋙ Lv n).obj j)) := fun j =>
    kanComplex_of_isLevelKan (hD j).1 n
  obtain ⟨j, hkj, hj⟩ := exists_stage_eq m (D ⋙ Lv n) w w' h2
  exact ⟨j, hkj, (levelToOrdered_natural (forgetSeq.map (D.map (homOfLE hkj))) n m w).trans
    (Eq.trans (congrArg (levelToOrdered (forgetSeq.obj (D.obj j)) n m)
      ((lev_eq_hπMap (D.map (homOfLE hkj)) n m w).trans
        (hj.trans (lev_eq_hπMap (D.map (homOfLE hkj)) n m w').symm)))
    (levelToOrdered_natural (forgetSeq.map (D.map (homOfLE hkj))) n m w').symm)⟩

end StableAdams.PLocalPicardGroup.LocalSphere
