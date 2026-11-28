/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.StableHomotopyGroup
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.WhiteheadDetection
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.Representability
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.Fibrant
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of local spectra in the ordinary `p`-local model

For a small filtered diagram `D` of local (`J_p`-fibrant) spectra:

* **`colimit_local`**: `colim D` is again local (level-Kan `Ω` by `colimit_levelKan_omega`, and `s •`
  bijective on its stable groups because they are the colimit of the stage groups);
* **`isIso_piSeq_centralUnit_of_local`**: on a local spectrum the derived `p`-local groups
  `π_q(Lc p -)` are the naive groups (`centralUnit` induces isomorphisms);
* **`localColimDerivedIso`**: `π_q^{(p)}(colim D) = π_q(U (Lc p (colim D))) ≅ colim_k π_q(U D_k)`, the
  derived `p`-local stable groups of the colimit are the colimit of the derived groups of the stages.
-/

open CategoryTheory Limits

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SmashingLocalization

variable {J : Type} [SmallCategory J] [IsFiltered J] (p : ℕ) (D : J ⥤ SymmetricSpectrum)
  (hD : ∀ k, (Jp p).rlp (terminal.from (D.obj k)))

omit [IsFiltered J] in
include hD in
lemma stage_smul_bijective (k : J) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}) (q : ℤ) :
    Function.Bijective (fun x : (forgetSeq.obj (D.obj k)).stableHomotopyGroup q => s.1 • x) :=
  ((rlp_genJp_terminal_iff_smul p (D.obj k)).1 (hD k)).2 s q

include hD in
/-- **A filtered colimit of local spectra is local.** -/
theorem colimit_local : (Jp p).rlp (terminal.from (colimit D)) := by
  have hD' : ∀ k, IsLevelKan (D.obj k) ∧ IsOmegaSpectrum (D.obj k) := fun k => local_kan_omega p (hD k)
  rw [rlp_genJp_terminal_iff_smul]
  refine ⟨colimit_levelKan_omega D hD', fun s q => ?_⟩
  have key : ∀ x : (forgetSeq.obj (colimit D)).stableHomotopyGroup q, s.1 • x = 0 → x = 0 := by
    intro x hx
    obtain ⟨k, a, rfl⟩ := gen_colim_stage_rep D hD' q x
    have h0 : Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q (s.1 • a) =
        Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q 0 := by
      rw [map_nsmul, hx, map_zero]
    obtain ⟨k', u, hu⟩ := gen_colim_stage_eq D hD' q k _ _ h0
    rw [map_nsmul, map_zero] at hu
    have hu0 : Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map u)) q a = 0 :=
      (stage_smul_bijective p D hD k' s q).1 (hu.trans (smul_zero _).symm)
    have hw : Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q a =
        Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k')) q
          (Spectrum.stableHomotopyGroupMap (forgetSeq.map (D.map u)) q a) := by
      rw [← ConcreteCategory.comp_apply, ← Spectrum.stableHomotopyGroupMap_comp, ← Functor.map_comp, colimit.w]
    rw [hw, hu0, map_zero]
  refine ⟨fun x y hxy => ?_, fun x => ?_⟩
  · have h : s.1 • (x - y) = 0 := by
      rw [smul_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (key _ h)
  · obtain ⟨k, a, rfl⟩ := gen_colim_stage_rep D hD' q x
    obtain ⟨b, rfl⟩ := (stage_smul_bijective p D hD k s q).2 a
    exact ⟨Spectrum.stableHomotopyGroupMap (forgetSeq.map (colimit.ι D k)) q b, (map_nsmul _ _ _).symm⟩

/-- **On a local spectrum the derived `p`-local groups are the naive groups.** -/
theorem isIso_piSeq_centralUnit_of_local {Z : SymmetricSpectrum} (hZ : (Jp p).rlp (terminal.from Z))
    (q : ℤ) : IsIso ((piSeq q).map (centralUnit p Z)) :=
  (local_WJp_iff_isIso_piSeq p _ hZ (Lc_local p Z)).1 (centralUnit_WJp p Z) q

include hD in
/-- **Derived `p`-local groups of a filtered colimit of local spectra are the colimit of the stage
groups.** -/
def localColimDerivedIso (q : ℤ) : (piSeq q).obj (Lc p (colimit D)) ≅ colimit (D ⋙ piSeq q) :=
  haveI := isIso_piSeq_centralUnit_of_local p (colimit_local p D hD) q
  (asIso ((piSeq q).map (centralUnit p (colimit D)))).symm ≪≫
    (isColimit_piSeq_colimit D (fun k => local_kan_omega p (hD k)) q).coconePointUniqueUpToIso
      (colimit.isColimit _)

end StableAdams.PLocalPicardGroup.LocalSphere
