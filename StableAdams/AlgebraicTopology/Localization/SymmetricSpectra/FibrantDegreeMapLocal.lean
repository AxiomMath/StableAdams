module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J_p`-fibrant spectra are the level-Kan `Ω`-spectra local for the prime-to-`p` degree maps

For `s > 0` prime to `p` let `F_n d_s : F_nC_s ⟶ F_nC` be the free degree-`s` map on the `n`-th free
shift (`d_s = dPoly s` the degree-`s` polygon map).

* **`rlp_genJp_terminal_iff_local`**: a spectrum `Z` is `J_p`-fibrant iff it is a level-Kan
  `Ω`-spectrum (= `J`-fibrant) and every `Map(F_n d_s, Z)` is a weak equivalence (the
  `F_n d_s`-local objects); via the degree-square form `rlp_genJp_iff_deg_of_levelKan`,
  `isDegSquareHC_terminal_iff` and the enriched free adjunction `phiG` (`phiG_natural`).
-/

open CategoryTheory Limits MorphismProperty Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

/-- Weakness transported along a commutative square with weak vertical sides (generic). -/
theorem weak_iff_of_square {P Q R S : SSet.{0}} {a : P ⟶ Q} {e1 : Q ⟶ S} {e2 : P ⟶ R} {b : R ⟶ S}
    (h : a ≫ e1 = e2 ≫ b) (w1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e1)
    (w2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence e2) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence b := by
  constructor
  · intro ha
    have h1 := ha.comp w1
    rw [h] at h1
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right w2 h1
  · intro hb
    have h1 := w2.comp hb
    rw [← h] at h1
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left w1 h1

/-- `Map(F_n d, Z)` is weak iff precomposition with `d` on level `n` is. -/
theorem mapPre_freeMap_weak_iff {A B : PointedSSet.{0}} (d : A ⟶ B) (Z : SymmetricSpectrum) (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map ((freeSpectrum n).map d).op).app Z).right ↔
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MonoidalClosed.pre d).app ((evSpectrum n).obj Z)).right :=
  weak_iff_of_square (congrArg CommaMorphism.right (phiG_natural n d Z))
    (weak_iso_right ((phiG n A).app Z)) (weak_iso_right ((phiG n B).app Z))

/-- **`J_p`-fibrant objects are the `F_n d_s`-local level-Kan `Ω`-spectra.** -/
theorem rlp_genJp_terminal_iff_local (p : ℕ) (Z : SymmetricSpectrum) :
    (Jp p).rlp (terminal.from Z) ↔ (IsLevelKan Z ∧ IsOmegaSpectrum Z) ∧
      ∀ (n : ℕ) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}),
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
          ((MapG.map ((freeSpectrum n).map (dPoly s.1 s.2.1)).op).app Z).right := by
  rw [rlp_genJp_iff_deg_of_levelKan p (terminal.from Z) isLevelKan_terminal,
    ← rlp_genJ_iff_hc_of_levelKan _ isLevelKan_terminal, rlp_genJ_terminal_iff_omega]
  refine and_congr Iff.rfl (forall_congr' fun n => forall_congr' fun s => ?_)
  rw [isDegSquareHC_terminal_iff, mapPre_freeMap_weak_iff]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
