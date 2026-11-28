module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.UnitCofiberConnectivity
public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.KillingStage
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtCone
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.KillingTower
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bottom-degree Hurewicz along the actual `p`-local unit `S_(p) ⟶ HR`, and homology detection

`R = ℤ_(p)`, `u : S_(p) ⟶ HR` the `p`-local unit (`localizedCoefficientUnit`), `D = C(Qu)` its derived
cofiber. For a spectrum `E`, the **Hurewicz map** is the actual map `u ▷ QE` on true groups,

`π_i^{(p)} E = π_i(S_(p) ∧ QE) ⟶ π_i(HR ∧ QE) = H_i(E; R)`.

* `cone_subsingleton_of`, `tg_bijective_of_cone`: the true-group Puppe sequence of a map of cofibrant spectra
  (`sym_target`, `sym_cone`, `sym_susp`, `suspTrueEquiv_natural`);
* **`Rp_unitCofiber_connective`**: `π_j(S_(p) ∧ D) = 0` for `j ≤ 1`;
* **`hurewicz_le`**: if `π_q^{(p)} E = 0` for `q < n`, the Hurewicz map is bijective in every degree `i ≤ n`;
  in particular **`hurewicz_bottom`** in degree `n`.
  The cone of the Hurewicz map is `(S_(p) ∧ D) ∧ QE`, which the `p`-local smash connectivity `smash_conn` kills in
  degrees `≤ n + 1`;
* **`lpi_vanish_of_homology`**: a `p`-locally bounded below spectrum with vanishing `H_*(-; R)` has
  vanishing `π_*^{(p)}`.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.RatHur StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.ModStab CellSusp StableAdams.PLocalPicardGroup.FilteredStable StableAdams.EilenbergMacLaneRingSpectrum StableAdams.EilenbergMacLanePiZero

/-! ### The true-group Puppe sequence of a map of cofibrant spectra -/

section Puppe

variable {A B : SymmetricSpectrum} (hA : IsCof A) (hB : IsCof B) (h : A ⟶ B)

include hA hB in
/-- `π_q C(h) = 0` when `π_{q-1} h` is injective and `π_q h` is onto. -/
theorem cone_subsingleton_of (q : ℤ) (hinj : Function.Injective ((trueGroups (q - 1)).map h))
    (hsurj : Function.Surjective ((trueGroups q).map h)) : Subsingleton ((trueGroups q).obj (cA h)) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have hinj' : Function.Injective ((trueGroups n).map h) := by
    rw [show n + 1 - 1 = n by omega] at hinj; exact hinj
  have hs := suspMap_true_injective n (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) h hinj'
  have ex1 := LesTarget.sym_target hA hB h (n + 1)
  have ex2 := LesCone.sym_cone hA hB h (n + 1)
  have ex3 := LesCone.sym_susp hA hB h (n + 1)
  have hz : ∀ x : (trueGroups (n + 1)).obj (cA h), x = 0 := by
    intro x
    have hc0 : (trueGroups (n + 1)).map (CofBdry.suspMap h)
        ((trueGroups (n + 1)).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h) x) = 0 :=
      (ex3 _).2 ⟨x, rfl⟩
    have hc : (trueGroups (n + 1)).map (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) h) x = 0 :=
      (injective_iff_map_eq_zero ((trueGroups (n + 1)).map (CofBdry.suspMap h)).hom).1 hs _ hc0
    obtain ⟨y, rfl⟩ := (ex2 x).1 hc
    obtain ⟨z, rfl⟩ := hsurj y
    exact (ex1 _).2 ⟨z, rfl⟩
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

include hA hB in
/-- `π_n h` is bijective when `π_n C(h) = π_{n+1} C(h) = 0`. -/
theorem tg_bijective_of_cone (n : ℤ) (h0 : Subsingleton ((trueGroups n).obj (cA h)))
    (h1 : Subsingleton ((trueGroups (n + 1)).obj (cA h))) : Function.Bijective ((trueGroups n).map h) := by
  have ex1 := LesTarget.sym_target hA hB h n
  have ex3 := LesCone.sym_susp hA hB h (n + 1)
  refine ⟨?_, fun y => (ex1 y).1 (@Subsingleton.elim _ h0 _ _)⟩
  have hs : Function.Injective ((trueGroups (n + 1)).map (CofBdry.suspMap h)) := by
    refine (injective_iff_map_eq_zero ((trueGroups (n + 1)).map (CofBdry.suspMap h)).hom).2 fun z hz => ?_
    obtain ⟨c, rfl⟩ := (ex3 z).1 hz
    rw [@Subsingleton.elim _ h1 c 0, map_zero]
  intro x y hxy
  let eA := suspTrueEquiv n ⟨A, hA⟩
  let eB := suspTrueEquiv n ⟨B, hB⟩
  have hx := suspTrueEquiv_natural n (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) h (eA.symm x)
  have hy := suspTrueEquiv_natural n (A := ⟨A, hA⟩) (B := ⟨B, hB⟩) h (eA.symm y)
  rw [AddEquiv.apply_symm_apply] at hx hy
  have e : eA.symm x = eA.symm y := hs (eB.injective (hx.trans (hxy.trans hy.symm)))
  simpa using congrArg eA e

end Puppe

/-- Transfer of injectivity and surjectivity along a commutative square with bijective sides. -/
theorem bij_square {α β γ δ : Type} (f : α → β) (f' : γ → δ) (g : α → γ) (g' : β → δ)
    (hsq : ∀ x, g' (f x) = f' (g x)) (hg : Function.Bijective g) (hg' : Function.Bijective g') :
    (Function.Injective f ↔ Function.Injective f') ∧ (Function.Surjective f ↔ Function.Surjective f') := by
  refine ⟨⟨fun hf a b hab => ?_, fun hf x y hxy => ?_⟩, ⟨fun hf d => ?_, fun hf b => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hg.2 a
    obtain ⟨y, rfl⟩ := hg.2 b
    rw [← hsq, ← hsq] at hab
    rw [hf (hg'.1 hab)]
  · exact hg.1 (hf (by rw [← hsq, ← hsq, hxy]))
  · obtain ⟨b, rfl⟩ := hg'.2 d
    obtain ⟨x, rfl⟩ := hf b
    exact ⟨g x, (hsq x).symm⟩
  · obtain ⟨c, hc⟩ := hf (g' b)
    obtain ⟨x, rfl⟩ := hg.2 c
    exact ⟨x, hg'.1 ((hsq x).trans hc)⟩

/-- The true-group form of `bij_square` for a commutative square of spectra with stable-equivalence sides. -/
theorem tg_square {A B A' B' : SymmetricSpectrum} (h : A ⟶ B) (h' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (sq : h ≫ b = a ≫ h') (ha : WOmega a) (hb : WOmega b) (n : ℤ) :
    (Function.Injective ((trueGroups n).map h) ↔ Function.Injective ((trueGroups n).map h')) ∧
      (Function.Surjective ((trueGroups n).map h) ↔ Function.Surjective ((trueGroups n).map h')) :=
  bij_square _ _ _ _ (fun x => by rw [Hom.tg_comp, Hom.tg_comp, sq]) (Hom.trueGroups_bij _ ha n)
    (Hom.trueGroups_bij _ hb n)

/-! ### Locality -/

variable (p : ℕ)

theorem IsPLoc.of_WOmega {A B : SymmetricSpectrum} (f : A ⟶ B) (hf : WOmega f) (hB : IsPLoc p B) : IsPLoc p A :=
  (rlp_genJp_terminal_iff_of_levelW p (omegaRep.map f)
    (levelW_of_WOmega_of_rlp_terminal _ ((WOmega_iff_WOmega_omegaRep f).1 hf) (omegaRep_rlp A) (omegaRep_rlp B))
    (omegaRep_levelKan A) (omegaRep_levelKan B)).2 hB

theorem unitX_WOmega_of_loc {X : SymmetricSpectrum} (hX : IsCof X) (hl : IsPLoc p X) : WOmega (unitX p X) :=
  WOmega_of_WJp_of_local p _ (unitX_WJp p hX) hl (smash_omega_local p hX)

/-! ### The unit cofiber, `p`-locally -/

theorem QRp_loc : IsPLoc p (cofRep.obj (Rp p)) :=
  IsPLoc.of_WOmega p (cofRepπ.app _) (q_WOmega _) (omegaRep_local_of_rlp_Jp p (Rp_local p))

variable [Fact p.Prime]

theorem unitCofiber_cof : IsCof (unitCofiber p) := attached_cof _ (cofRep_cofibrant _) (cofRep_cofibrant _)

theorem QHR_loc : IsPLoc p (cofRep.obj (HRp p)) :=
  IsPLoc.of_WOmega p (cofRepπ.app _) (q_WOmega _) (omegaRep_local_of_rlp_Jp p (localCoefficient_jpFibrant p))

/-- **`π_j(S_(p) ∧ D) = 0` for `j ≤ 1`.** -/
theorem Rp_unitCofiber_connective (j : ℤ) (hj : j ≤ 1) :
    Subsingleton ((trueGroups j).obj (Rp p ⊗ unitCofiber p)) := by
  let h := cofRep.map (unitP p)
  have hA := cofRep_cofibrant (Rp p)
  have hB := cofRep_cofibrant (HRp p)
  have sq : h ≫ unitX p _ = unitX p _ ≫ Rp p ◁ h := unitX_natural p h
  have hsq := fun q => tg_square h (Rp p ◁ h) _ _ sq (unitX_WOmega_of_loc p hA (QRp_loc p))
    (unitX_WOmega_of_loc p hB (QHR_loc p)) q
  have hinj : Function.Injective ((trueGroups (j - 1)).map h) := by
    rcases lt_or_eq_of_le (show j - 1 ≤ 0 by omega) with hn | hn
    · have : Subsingleton ((trueGroups (j - 1)).obj (Rp p)) := Rp_trueGroups_subsingleton p (j - 1) hn
      have : Subsingleton ((trueGroups (j - 1)).obj (cofRep.obj (Rp p))) :=
        ⟨fun x y => (qTrueE (j - 1) (Rp p)).injective (Subsingleton.elim _ _)⟩
      exact fun x y _ => Subsingleton.elim x y
    · rw [hn]; exact (unitQ_trueZero_bijective p).1
  have hsurj : Function.Surjective ((trueGroups j).map h) := by
    by_cases hj0 : j = 0
    · rw [hj0]; exact (unitQ_trueZero_bijective p).2
    · have : Subsingleton ((trueGroups j).obj (HRp p)) := HR_true_subsingleton p j hj0
      have : Subsingleton ((trueGroups j).obj (cofRep.obj (HRp p))) :=
        ⟨fun a b => (qTrueE j (HRp p)).injective (Subsingleton.elim _ _)⟩
      exact fun y => ⟨0, Subsingleton.elim _ _⟩
  have hc := cone_subsingleton_of (tensor_cof (Rp_cof p) hA) (tensor_cof (Rp_cof p) hB) (Rp p ◁ h) j
    ((hsq (j - 1)).1.1 hinj) ((hsq j).2.1 hsurj)
  exact ((trueGroups j).mapIso (TensorCone.attIso (Rp p) h)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.1 hc

/-- `S_(p) ∧ D` as a cofibrant spectrum. -/
abbrev RpD : CofSp := ⟨Rp p ⊗ unitCofiber p, tensor_cof (Rp_cof p) (unitCofiber_cof p)⟩

theorem RpD_loc (Y : SymmetricSpectrum) (hY : IsCof Y) : IsPLoc p ((RpD p).obj ⊗ Y) :=
  IsPLoc.of_iso p (α_ _ _ _).symm (smash_omega_local p (tensor_cof (unitCofiber_cof p) hY))

/-! ### Bottom-degree Hurewicz -/

/-- **Hurewicz below and at the bottom degree**: if `π_q^{(p)} E = 0` for `q < n`, the actual Hurewicz map
`π_i^{(p)} E ⟶ H_i(E; ℤ_(p))` along `u : S_(p) ⟶ HR` is bijective for every `i ≤ n`. -/
theorem hurewicz_le (E : SymmetricSpectrum) (n : ℤ) (hE : ∀ q < n, Subsingleton (lpi p q E)) (i : ℤ)
    (hi : i ≤ n) : Function.Bijective ((trueGroups i).map (unitP p ▷ cofRep.obj E)) := by
  have hQ := cofRep_cofibrant E
  have hcone := smash_conn n (RpD p) (RpD_loc p) 1 (Rp_unitCofiber_connective p) E hE
  let Qu := cofRep.map (unitP p)
  let g := cofRep.obj E ◁ Qu
  have hA : IsCof (cofRep.obj E ⊗ cofRep.obj (Rp p)) := tensor_cof hQ (cofRep_cofibrant _)
  have hB : IsCof (cofRep.obj E ⊗ cofRep.obj (HRp p)) := tensor_cof hQ (cofRep_cofibrant _)
  -- the cone of `S_(p) ◁ g` is `(S_(p) ∧ D) ∧ QE`
  let e : cA (Rp p ◁ g) ≅ (RpD p).obj ⊗ cofRep.obj E :=
    TensorCone.attIso (Rp p) g ≪≫ whiskerLeftIso (Rp p) (TensorCone.attIso (cofRep.obj E) Qu) ≪≫
      whiskerLeftIso (Rp p) (β_ (cofRep.obj E) (unitCofiber p)) ≪≫ (α_ _ _ _).symm
  have hc : ∀ j ≤ n + 1, Subsingleton ((trueGroups j).obj (cA (Rp p ◁ g))) := fun j hj =>
    ((trueGroups j).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 (hcone j hj)
  have hb'' := tg_bijective_of_cone (tensor_cof (Rp_cof p) hA) (tensor_cof (Rp_cof p) hB) (Rp p ◁ g) i
    (hc i (by omega)) (hc (i + 1) (by omega))
  -- back to `g` along the actual units
  have hlA : IsPLoc p (cofRep.obj E ⊗ cofRep.obj (Rp p)) :=
    IsPLoc.of_WOmega p (cofRep.obj E ◁ cofRepπ.app (Rp p)) (whiskerLeft_WOmega_of_cof' hQ _ (q_WOmega _))
      (IsPLoc.of_iso p (β_ _ _) (smash_omega_local p hQ))
  have hlB : IsPLoc p (cofRep.obj E ⊗ cofRep.obj (HRp p)) :=
    IsPLoc.of_WOmega p (cofRep.obj E ◁ cofRepπ.app (HRp p)) (whiskerLeft_WOmega_of_cof' hQ _ (q_WOmega _))
      (IsPLoc.of_iso p (β_ _ _) (homology_jpLocal (plocal_R p) E))
  have s1 := tg_square g (Rp p ◁ g) _ _ (unitX_natural p g) (unitX_WOmega_of_loc p hA hlA)
    (unitX_WOmega_of_loc p hB hlB) i
  have hg : Function.Bijective ((trueGroups i).map g) := ⟨s1.1.2 hb''.1, s1.2.2 hb''.2⟩
  -- the braiding
  have s2 := tg_square g (Qu ▷ cofRep.obj E) (β_ _ _).hom (β_ _ _).hom
    (BraidedCategory.braiding_naturality_right (cofRep.obj E) Qu)
    (MorphismProperty.of_isIso WOmega _) (MorphismProperty.of_isIso WOmega _) i
  have hg2 : Function.Bijective ((trueGroups i).map (Qu ▷ cofRep.obj E)) := ⟨s2.1.1 hg.1, s2.2.1 hg.2⟩
  -- the replacement arrows
  have sq3 : Qu ▷ cofRep.obj E ≫ cofRepπ.app (HRp p) ▷ cofRep.obj E =
      cofRepπ.app (Rp p) ▷ cofRep.obj E ≫ unitP p ▷ cofRep.obj E := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, cofRepπ.naturality]
    rfl
  have s3 := tg_square _ _ _ _ sq3 (whiskerRight_WOmega_of_cof' hQ _ (q_WOmega _))
    (whiskerRight_WOmega_of_cof' hQ _ (q_WOmega _)) i
  exact ⟨s3.1.1 hg2.1, s3.2.1 hg2.2⟩

/-- **Bottom-degree Hurewicz**: `π_n^{(p)} E ≅ H_n(E; ℤ_(p))` along the actual unit, when `π_q^{(p)} E = 0` for
`q < n`. -/
theorem hurewicz_bottom (E : SymmetricSpectrum) (n : ℤ) (hE : ∀ q < n, Subsingleton (lpi p q E)) :
    Function.Bijective ((trueGroups n).map (unitP p ▷ cofRep.obj E)) :=
  hurewicz_le p E n hE n le_rfl

/-! ### Homology detection -/

/-- **A `p`-locally bounded below spectrum with vanishing `H_*(-; ℤ_(p))` has vanishing `π_*^{(p)}`.** -/
theorem lpi_vanish_of_homology (E : SymmetricSpectrum) (a : ℤ) (ha : ∀ q < a, Subsingleton (lpi p q E))
    (hH : ∀ q, Subsingleton (Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) q E)) (q : ℤ) : Subsingleton (lpi p q E) := by
  have key : ∀ k : ℕ, ∀ q < a + k, Subsingleton (lpi p q E) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      intro q hq
      rcases lt_or_eq_of_le (show q ≤ a + k by push_cast at hq; omega) with hlt | heq
      · exact ih q hlt
      · rw [heq]
        exact subsingleton_of_bijective_inv _ (hurewicz_bottom p E (a + k) ih) (hH _)
  exact key (q - a + 1).toNat q (by omega)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
