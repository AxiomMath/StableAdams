module

public import Mathlib.Algebra.Category.Grp.Colimits
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable weak equivalences of `Ω`-spectra are level weak equivalences

`isStableWeakEquivalence_iff_isLevelWeakEquivalence`: for a map `f : E ⟶ F` between
`Ω`-spectra (`Spectrum.IsOmegaSpectrum`: every realized adjoint `|Eₙ| → Ω|Eₙ₊₁|` is a weak
homotopy equivalence; no connectedness, no level Kan hypothesis), `f` is a stable weak
equivalence iff every `fₙ` is a simplicial weak equivalence.

Steps: for an `Ω`-spectrum every suspension map `π_r(|Eₙ|) → π_{r+1}(|Eₙ₊₁|)`, `r ≥ 1`, is
bijective (`bijective_suspMap`), so the colimit legs of the stable diagram are bijective and a
stable weak map is bijective on `π_{s+2}(|fₙ|)` at the basepoint, hence on `π₁` too; the loop map
`Ω|fₙ₊₁|` is then weak at all components (`LoopWeak.isWeakHomotopyEquivalence_pathPost`), and the
adjoint square with two-out-of-three gives `|fₙ|` weak.
-/

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

open Spectrum RealizationPiZero PtSSet StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

/-! ### Colimits of bijective `ℕ`-diagrams -/

lemma bijective_map_of_succ (F : ℕ ⥤ AddCommGrpCat.{u})
    (hF : ∀ k, Function.Bijective (F.map (homOfLE (Nat.le_succ k)))) :
    ∀ k k' (h : k ≤ k'), Function.Bijective (F.map (homOfLE h)) := by
  intro k k' h
  induction k', h using Nat.le_induction with
  | base =>
    rw [show homOfLE (le_refl k) = 𝟙 k from rfl, F.map_id]
    exact Function.bijective_id
  | succ k' hk ih =>
    rw [show homOfLE (hk.trans (Nat.le_succ k')) = homOfLE hk ≫ homOfLE (Nat.le_succ k') from rfl,
      F.map_comp]
    exact (hF k').comp ih

lemma bijective_colimit_ι (F : ℕ ⥤ AddCommGrpCat.{u})
    (hF : ∀ k k' (h : k ≤ k'), Function.Bijective (F.map (homOfLE h))) (k : ℕ) :
    Function.Bijective (colimit.ι F k) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨m, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq F a b hab
    have hfg' : f = g := Subsingleton.elim _ _
    subst hfg'
    exact (hF k m (leOfHom f)).1 (by rwa [show homOfLE (leOfHom f) = f from rfl])
  · obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep F x
    obtain ⟨a, ha⟩ := (hF k (max j k) (le_max_right j k)).2
      (F.map (homOfLE (le_max_left j k)) y)
    refine ⟨a, ?_⟩
    rw [← colimit.w F (homOfLE (le_max_right j k)), ConcreteCategory.comp_apply, ha,
      ← ConcreteCategory.comp_apply, colimit.w]

/-! ### Suspension maps of `Ω`-spectra -/

variable {E F : Spectrum.{u}}

lemma realAdjoint_base (E : Spectrum.{u}) (n : ℕ) :
    E.realAdjoint n (E.rb n) = Path.refl (E.rb (n + 1)) := by
  ext t
  exact realStruct_base E n t

/-- `suspMap n (k+1)` is the loop shift after `π_{k+1}` of the realized adjoint. -/
lemma suspMap_eq (E : Spectrum.{u}) (n k : ℕ) :
    E.suspMap n (k + 1) = loopShiftMulEquiv k (E.rb (n + 1)) ∘
      hgMap (E.realAdjoint n) (realAdjoint_base E n) := by
  funext a
  induction a using Quotient.inductionOn with
  | h p => rfl

/-- **For an `Ω`-spectrum the suspension maps are bijective in positive degrees.** -/
theorem bijective_suspMap (hE : E.IsOmegaSpectrum) (n k : ℕ) :
    Function.Bijective (E.suspMap n (k + 1)) := by
  rw [suspMap_eq]
  exact (loopShiftMulEquiv k _).bijective.comp
    ((LoopWeak.bijective_hgMap_iff _ _).2 ((hE n).2 k (E.rb n)))

/-! ### Level maps from stable maps -/

/-- The basepoint form of the induced map on `π_r(|fₙ|)`. -/
abbrev lev (f : E ⟶ F) (n r : ℕ) :
    HomotopyGroup (Fin r) (|toSSet.obj (E.E n)|) (E.rb n) →
      HomotopyGroup (Fin r) (|toSSet.obj (F.E n)|) (F.rb n) :=
  basedHomotopyGroupMap (realMap f n).f (realMap f n).map_pt

lemma lev_bijective_iff (f : E ⟶ F) (n r : ℕ) :
    Function.Bijective (lev f n r) ↔
      Function.Bijective (homotopyGroupMap (Fin r) (realMap f n).f (E.rb n)) := by
  have : ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) (x : X)
      (y : Y) (hg : g x = y), Function.Bijective (basedHomotopyGroupMap (N := Fin r) g hg) ↔
        Function.Bijective (homotopyGroupMap (Fin r) g x) := by
    intro X Y _ _ g x y hg
    subst hg
    have : basedHomotopyGroupMap (N := Fin r) g (rfl : g x = g x) =
        homotopyGroupMap (Fin r) g x := by
      funext a
      induction a using Quotient.inductionOn
      rfl
    rw [this]
  exact this _ _ _ _

lemma suspMap_naturality (f : E ⟶ F) (n r : ℕ) :
    F.suspMap n r ∘ lev f n r = lev f (n + 1) (r + 1) ∘ E.suspMap n r := by
  funext a
  induction a using Quotient.inductionOn with
  | h p => exact congrArg (Quotient.mk _) (suspLoop_naturality f n r p)

/-- A stable weak map of `Ω`-spectra is bijective on every diagram stage. -/
lemma bijective_levelHom (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) {f : E ⟶ F}
    (hf : IsStableWeakEquivalence f) (q : ℤ) (k : ℕ) :
    Function.Bijective (lev f (stableN0 q + k) (stableS0 q + k + 2)) := by
  have hsucc : ∀ (G : Spectrum.{u}), G.IsOmegaSpectrum → ∀ k k' (h : k ≤ k'),
      Function.Bijective ((G.stableDiagram q).map (homOfLE h)) := by
    intro G hG
    refine bijective_map_of_succ _ fun k => ?_
    rw [stableDiagram_map_succ]
    exact (Additive.ofMul.bijective.comp
      (bijective_suspMap hG (stableN0 q + k) (stableS0 q + k + 1))).comp
      Additive.toMul.bijective
  have hιE := bijective_colimit_ι _ (hsucc E hE) k
  have hιF := bijective_colimit_ι _ (hsucc F hF) k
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

lemma exists_stage (n s : ℕ) : ∃ (q : ℤ) (k : ℕ), stableN0 q + k = n ∧ stableS0 q + k = s := by
  refine ⟨(s : ℤ) + 2 - n, min n s, ?_, ?_⟩ <;> simp only [stableN0, stableS0] <;> omega

/-- A stable weak map of `Ω`-spectra is bijective on `π_{s+2}` of every level. -/
lemma bijective_lev_add_two (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) {f : E ⟶ F}
    (hf : IsStableWeakEquivalence f) (n s : ℕ) : Function.Bijective (lev f n (s + 2)) := by
  obtain ⟨q, k, h1, h2⟩ := exists_stage n s
  subst h1 h2
  exact bijective_levelHom hE hF hf q k

/-- ... and on `π₁`. -/
lemma bijective_lev_one (hE : E.IsOmegaSpectrum) (hF : F.IsOmegaSpectrum) {f : E ⟶ F}
    (hf : IsStableWeakEquivalence f) (n : ℕ) : Function.Bijective (lev f n 1) := by
  have h2 := bijective_lev_add_two hE hF hf (n + 1) 0
  have hc : Function.Bijective (F.suspMap n 1 ∘ lev f n 1) := by
    rw [suspMap_naturality]
    exact h2.comp (bijective_suspMap hE n 0)
  exact (Function.Bijective.of_comp_iff' (bijective_suspMap hF n 0) _).1 hc

/-- **Stable weak maps of `Ω`-spectra are level weak; conversely level weak maps are stable
weak.** -/
theorem isStableWeakEquivalence_iff_isLevelWeakEquivalence (hE : E.IsOmegaSpectrum)
    (hF : F.IsOmegaSpectrum) (f : E ⟶ F) :
    IsStableWeakEquivalence f ↔ IsLevelWeakEquivalence f := by
  refine ⟨fun hf n => ?_, fun hf => levelWeak_le_stableWeak hf⟩
  have hpos : ∀ m (k : ℕ), Function.Bijective
      (homotopyGroupMap (Fin (k + 1)) (realMap f m).f (E.rb m)) := by
    intro m k
    rw [← lev_bijective_iff]
    cases k with
    | zero => exact bijective_lev_one hE hF hf m
    | succ k => exact bijective_lev_add_two hE hF hf m k
  have hloop := LoopWeak.isWeakHomotopyEquivalence_pathPost (realMap f (n + 1)).f
    (realMap f (n + 1)).map_pt (hpos (n + 1))
  have hsq : (F.realAdjoint n).comp (realMap f n).f =
      (pathPost (realMap f (n + 1)).f (realMap f (n + 1)).map_pt).comp (E.realAdjoint n) := by
    ext e t
    exact realStruct_naturality f n e t
  have hcomp : IsWeakHomotopyEquivalence ((F.realAdjoint n).comp (realMap f n).f) := by
    rw [hsq]
    exact hloop.comp (hE n)
  exact (IsWeakHomotopyEquivalence.comp_iff_left (hF n)).1 hcomp

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks
