module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive `Ω`-spectra and the positive-level comparison `E → Q E`

A spectrum `E` is a *positive*
`Ω`-spectrum when every realized adjoint `|Eₙ| → Ω|Eₙ₊₁|` with `n ≥ 1` is a weak homotopy
equivalence. Main results:

* `isLevelWeak_pos_of_isStableWeak`: a stable weak equivalence between positive `Ω`-spectra is a
  weak equivalence at every level `n ≥ 1` (the argument of
  `RelativeCategoryHammocks.isStableWeakEquivalence_iff_isLevelWeakEquivalence`, restricted to positive levels);
* `qUnit_pos_iff`: for every spectrum `E`, the natural map `Eₙ → (Q E)ₙ` is a weak equivalence for
  all `n > 0` **iff** `E` is a positive `Ω`-spectrum.
-/

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open Spectrum RealizationPiZero PtSSet StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift RelativeCategoryHammocks

/-- Positive `Ω`-spectra: the realized adjoints are weak homotopy equivalences in levels `≥ 1`. -/
def IsPositiveOmegaSpectrum (E : Spectrum.{u}) : Prop :=
  ∀ n, 1 ≤ n → IsWeakHomotopyEquivalence (E.realAdjoint n)

lemma IsOmegaSpectrum.isPositive {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) :
    IsPositiveOmegaSpectrum E := fun n _ => hE n

/-! ### Colimits of eventually bijective `ℕ`-diagrams -/

lemma bijective_map_of_succ_from (F : ℕ ⥤ AddCommGrpCat.{u}) (k₀ : ℕ)
    (hF : ∀ k, k₀ ≤ k → Function.Bijective (F.map (homOfLE (Nat.le_succ k)))) :
    ∀ k k' (h : k ≤ k'), k₀ ≤ k → Function.Bijective (F.map (homOfLE h)) := by
  intro k k' h hk
  induction k', h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl k) = 𝟙 k from rfl, F.map_id]
    exact Function.bijective_id
  | succ k' hk' ih =>
    rw [show homOfLE (hk'.trans (Nat.le_succ k')) = homOfLE hk' ≫ homOfLE (Nat.le_succ k')
      from rfl, F.map_comp]
    exact (hF k' (hk.trans hk')).comp ih

lemma bijective_colimit_ι_from (F : ℕ ⥤ AddCommGrpCat.{u}) (k : ℕ)
    (hF : ∀ k' k'' (h : k' ≤ k''), k ≤ k' → Function.Bijective (F.map (homOfLE h))) :
    Function.Bijective (colimit.ι F k) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨m, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq F a b hab
    have hfg' : f = g := Subsingleton.elim _ _
    subst hfg'
    exact (hF k m (leOfHom f) le_rfl).1 (by rwa [show homOfLE (leOfHom f) = f from rfl])
  · obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep F x
    obtain ⟨a, ha⟩ := (hF k (max j k) (le_max_right j k) le_rfl).2
      (F.map (homOfLE (le_max_left j k)) y)
    refine ⟨a, ?_⟩
    rw [← colimit.w F (homOfLE (le_max_right j k)), ConcreteCategory.comp_apply, ha,
      ← ConcreteCategory.comp_apply, colimit.w]

/-! ### Positive-level detection -/

variable {E F : Spectrum.{u}}

theorem bijective_suspMap_pos (hE : IsPositiveOmegaSpectrum E) (n k : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (E.suspMap n (k + 1)) := by
  rw [suspMap_eq]
  exact (loopShiftMulEquiv k _).bijective.comp
    ((LoopWeak.bijective_hgMap_iff _ _).2 ((hE n hn).2 k (E.rb n)))

lemma bijective_levelHom_pos (hE : IsPositiveOmegaSpectrum E) (hF : IsPositiveOmegaSpectrum F)
    {f : E ⟶ F} (hf : IsStableWeakEquivalence f) (q : ℤ) (k : ℕ) (hk : 1 ≤ stableN0 q + k) :
    Function.Bijective (lev f (stableN0 q + k) (stableS0 q + k + 2)) := by
  have hsucc : ∀ (G : Spectrum.{u}), IsPositiveOmegaSpectrum G → ∀ k' k'' (h : k' ≤ k''),
      k ≤ k' → Function.Bijective ((G.stableDiagram q).map (homOfLE h)) := by
    intro G hG
    refine bijective_map_of_succ_from _ k fun k' hk' => ?_
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp
      (bijective_suspMap_pos hG (stableN0 q + k') (stableS0 q + k' + 1) (by omega))).comp
      Additive.toMul.bijective
  have hιE := bijective_colimit_ι_from _ k (hsucc E hE)
  have hιF := bijective_colimit_ι_from _ k (hsucc F hF)
  have hst : Function.Bijective (stableHomotopyGroupMap f q) :=
    (ConcreteCategory.isIso_iff_bijective _).1 (hf q)
  have hcomm : ⇑(colimit.ι (F.stableDiagram q) k) ∘ ⇑((stableDiagramMap f q).app k) =
      ⇑(stableHomotopyGroupMap f q) ∘ ⇑(colimit.ι (E.stableDiagram q) k) := by
    funext a
    change (((stableDiagramMap f q).app k) ≫ colimit.ι (F.stableDiagram q) k) a =
      (colimit.ι (E.stableDiagram q) k ≫ stableHomotopyGroupMap f q) a
    exact (ConcreteCategory.congr_hom (ι_colimMap (stableDiagramMap f q) k) a).symm
  have h1 : Function.Bijective ((stableDiagramMap f q).app k) := by
    have h2 : Function.Bijective (⇑(colimit.ι (F.stableDiagram q) k) ∘
        ⇑((stableDiagramMap f q).app k)) := by
      rw [hcomm]; exact hst.comp hιE
    exact (Function.Bijective.of_comp_iff' hιF _).1 h2
  have h3 : ⇑((stableDiagramMap f q).app k) =
      Additive.ofMul ∘ lev f (stableN0 q + k) (stableS0 q + k + 2) ∘ Additive.toMul := by
    funext a
    rfl
  rw [h3] at h1
  have h4 := (Function.Bijective.of_comp_iff' Additive.ofMul.bijective _).1 h1
  exact (Function.Bijective.of_comp_iff _ Additive.toMul.bijective).1 h4

lemma bijective_lev_add_two_pos (hE : IsPositiveOmegaSpectrum E) (hF : IsPositiveOmegaSpectrum F)
    {f : E ⟶ F} (hf : IsStableWeakEquivalence f) (n s : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (lev f n (s + 2)) := by
  obtain ⟨q, k, h1, h2⟩ := exists_stage n s
  subst h1 h2
  exact bijective_levelHom_pos hE hF hf q k hn

lemma bijective_lev_one_pos (hE : IsPositiveOmegaSpectrum E) (hF : IsPositiveOmegaSpectrum F)
    {f : E ⟶ F} (hf : IsStableWeakEquivalence f) (n : ℕ) (hn : 1 ≤ n) :
    Function.Bijective (lev f n 1) := by
  have h2 := bijective_lev_add_two_pos hE hF hf (n + 1) 0 (by omega)
  have hc : Function.Bijective (F.suspMap n 1 ∘ lev f n 1) := by
    rw [suspMap_naturality]
    exact h2.comp (bijective_suspMap_pos hE n 0 hn)
  exact (Function.Bijective.of_comp_iff' (bijective_suspMap_pos hF n 0 hn) _).1 hc

/-- **A stable weak equivalence between positive `Ω`-spectra is a weak equivalence in every
level `n ≥ 1`.** -/
theorem isLevelWeak_pos_of_isStableWeak (hE : IsPositiveOmegaSpectrum E)
    (hF : IsPositiveOmegaSpectrum F) {f : E ⟶ F} (hf : IsStableWeakEquivalence f) (n : ℕ)
    (hn : 1 ≤ n) : SSetW.IsWeakEquivalence (toSSet.map (f.f n)) := by
  have hpos : ∀ m, 1 ≤ m → ∀ (k : ℕ), Function.Bijective
      (homotopyGroupMap (Fin (k + 1)) (realMap f m).f (E.rb m)) := by
    intro m hm k
    rw [← lev_bijective_iff]
    cases k with
    | zero => exact bijective_lev_one_pos hE hF hf m hm
    | succ k => exact bijective_lev_add_two_pos hE hF hf m k hm
  have hloop := LoopWeak.isWeakHomotopyEquivalence_pathPost (realMap f (n + 1)).f
    (realMap f (n + 1)).map_pt (hpos (n + 1) (by omega))
  have hsq : (F.realAdjoint n).comp (realMap f n).f =
      (pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n) := by
    ext e t
    exact realStruct_naturality f n e t
  have hcomp : IsWeakHomotopyEquivalence ((F.realAdjoint n).comp (realMap f n).f) := by
    rw [hsq]
    exact hloop.comp (hE n hn)
  exact (IsWeakHomotopyEquivalence.comp_iff_left (hF n hn)).1 hcomp

/-- Conversely, a map `f : E ⟶ F` into a positive `Ω`-spectrum which is weak in every level
`n ≥ 1` has positive `Ω` source. -/
theorem isPositiveOmega_of_levelWeak_pos (hF : IsPositiveOmegaSpectrum F) (f : E ⟶ F)
    (hf : ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (toSSet.map (f.f n))) :
    IsPositiveOmegaSpectrum E := by
  intro n hn
  have hf' : ∀ m, 1 ≤ m → IsWeakHomotopyEquivalence (realMap f m).f := hf
  have hloop := LoopWeak.isWeakHomotopyEquivalence_pathPost (realMap f (n + 1)).f
    (realMap f (n + 1)).map_pt (fun k => (hf' (n + 1) (by omega)).2 k _)
  have hsq : (F.realAdjoint n).comp (realMap f n).f =
      (pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n) := by
    ext e t
    exact realStruct_naturality f n e t
  have hcomp : IsWeakHomotopyEquivalence
      ((pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n)) := by
    rw [← hsq]
    exact (hF n hn).comp (hf' n hn)
  exact (IsWeakHomotopyEquivalence.comp_iff_left hloop).1 hcomp

/-- **The positive-level comparison.** For every spectrum `E`, the natural map `Eₙ → (Q E)ₙ` is a
weak equivalence for all `n > 0` iff `E` is a positive `Ω`-spectrum. -/
theorem qUnit_pos_iff (E : Spectrum.{u}) :
    (∀ n, 0 < n → SSetW.IsWeakEquivalence (toSSet.map ((qUnitNat.app E).f n))) ↔
      IsPositiveOmegaSpectrum E := by
  have hQ : IsPositiveOmegaSpectrum (qFunctor.obj E) :=
    IsOmegaSpectrum.isPositive (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2
  refine ⟨fun h => isPositiveOmega_of_levelWeak_pos hQ _ fun n hn => h n hn, fun hE n hn =>
    isLevelWeak_pos_of_isStableWeak hE hQ (OmegaSpectrumReplacement.isStableWeakEquivalence_qUnitHom E) n hn⟩

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
