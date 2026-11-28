/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Levels
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.CotensorRestriction
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.LevelComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.StableHomotopyGroup
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction along a degree-`s` polygon map on the stable groups of `[F₁C, Z]`

Let `Z` be a level-Kan `Ω`-spectrum. For a pointed map `d : L' ⟶ L`, the restriction
`[F₁d, Z] : [F₁L, Z] ⟶ [F₁L', Z]` is, at level `n` and through the level formula
`cotLevelIso 1 - n : [F₁K, Z]_n ≅ Map_*(K, Z_{1+n})`, the restriction `Map_*(d, Z_{1+n})`
(`pre_free_level`).

For the degree-`s` polygon map `d_s : C_s ⟶ C` and the degree-one collapse `a_s : C_s ⟶ C`, this gives,
on every stable group of `U[F₁C, Z]` (`stable_dPoly_eq_smul`):

  `π_q([F₁d_s, Z]) x = s • π_q([F₁a_s, Z]) x`,

and `π_q([F₁a_s, Z])` is bijective (`stable_aPoly_bijective`). The input is the level identity
`Map_*(d_s)_* = Map_*(a_s)_* ∘ (·)^s` (`dPoly_pre_eq_aPoly_pre_pow_level`), read through the actual
level formula and the ordered level maps `levelToOrdered`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab

attribute [-instance] CategoryTheory.catToReflQuiver

/-! ### Realized homotopy groups at a level -/

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.LevelToStableHomotopyGroup StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

/-- The realization of a pointed map, as a based continuous map. -/
abbrev rl {X Y : PointedSSet.{0}} (f : X ⟶ Y) : C(|X.right|, |Y.right|) := (SSet.toTop.map f.right).hom

/-- The basepoint of the realization of a level of `U W` is the retained basepoint. -/
lemma rb_eq (W : SymmetricSpectrum) (n : ℕ) :
    (forgetSeq.obj W).rb n = rbase ((evSpectrum n).obj W) :=
  realBase_toSP _

/-- The identification of `π_m |(U [F₁K, Z])_n|` with `π_m |Map_*(K, Z_{1+n})|` through the level
formula. -/
def levCmp (K : PointedSSet.{0}) (Z : SymmetricSpectrum) (n m : ℕ)
    (y : HomotopyGroup (Fin m) |PtSSet.toSSet.obj ((forgetSeq.obj ((ihom ((freeSpectrum 1).obj K)).obj Z)).E n)|
      ((forgetSeq.obj ((ihom ((freeSpectrum 1).obj K)).obj Z)).rb n)) :
    HomotopyGroup (Fin m) |((ihom K).obj ((evSpectrum (1 + n)).obj Z)).right|
      (rbase ((ihom K).obj ((evSpectrum (1 + n)).obj Z))) :=
  hgMap (rl ((cotLevelIso 1 K n).hom.app Z))
    (by rw [rb_eq]; exact rmap_base ((cotLevelIso 1 K n).hom.app Z)) y

/-- Realizations of isomorphisms of pointed simplicial sets are injective on homotopy groups. -/
lemma hgMap_rl_injective {X Y : PointedSSet.{0}} (e : X ≅ Y) {x : |X.right|} {y : |Y.right|}
    (h : rl e.hom x = y) (m : ℕ) : Function.Injective (hgMap (N := Fin m) (rl e.hom) h) := by
  have key : ∀ z : |X.right|, rl e.inv (rl e.hom z) = z := by
    intro z
    change (SSet.toTop.map e.inv.right) ((SSet.toTop.map e.hom.right) z) = z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Under.comp_right, Iso.hom_inv_id,
      Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  have hinv : rl e.inv y = x := by rw [← h, key]
  intro a b hab
  have back : ∀ c : HomotopyGroup (Fin m) |X.right| x,
      hgMap (rl e.inv) hinv (hgMap (rl e.hom) h c) = c := by
    intro c
    induction c using Quotient.inductionOn with | h q => ?_
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    ext t
    exact key (q.1 t)
  rw [← back a, ← back b, hab]

/-- Realizations of isomorphisms of pointed simplicial sets are bijective on homotopy groups. -/
lemma hgMap_rl_bijective {X Y : PointedSSet.{0}} (e : X ≅ Y) {x : |X.right|} {y : |Y.right|}
    (h : rl e.hom x = y) (m : ℕ) : Function.Bijective (hgMap (N := Fin m) (rl e.hom) h) := by
  refine ⟨hgMap_rl_injective e h m, fun c => ?_⟩
  have key : ∀ z : |Y.right|, rl e.hom (rl e.inv z) = z := by
    intro z
    change (SSet.toTop.map e.hom.right) ((SSet.toTop.map e.inv.right) z) = z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Under.comp_right, Iso.inv_hom_id,
      Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  have hinv : rl e.inv y = x := by
    rw [← h]
    change (SSet.toTop.map e.inv.right) ((SSet.toTop.map e.hom.right) x) = x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Under.comp_right, Iso.hom_inv_id,
      Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  refine ⟨hgMap (rl e.inv) hinv c, ?_⟩
  induction c using Quotient.inductionOn with | h q => ?_
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext t
  exact key (q.1 t)

/-- `levCmp` is injective (the level formula is an isomorphism). -/
lemma levCmp_injective (K : PointedSSet.{0}) (Z : SymmetricSpectrum) (n m : ℕ) :
    Function.Injective (levCmp K Z n m) :=
  hgMap_rl_injective ((cotLevelIso 1 K n).app Z) _ m

/-- `levCmp` is bijective. -/
lemma levCmp_bijective (K : PointedSSet.{0}) (Z : SymmetricSpectrum) (n m : ℕ) :
    Function.Bijective (levCmp K Z n m) :=
  hgMap_rl_bijective ((cotLevelIso 1 K n).app Z) _ m

/-- A commutative square of pointed maps realizes to a commutative square on homotopy groups
(generic, arbitrary basepoints). -/
lemma hgMap_square {X Y X' Y' : PointedSSet.{0}} (a : X ⟶ Y) (I : X ⟶ X') (J : Y ⟶ Y') (b : X' ⟶ Y')
    (hsq : a ≫ J = I ≫ b) {N : Type} {x : |X.right|} {y : |Y.right|} {x' : |X'.right|} {y' : |Y'.right|}
    (ha : rl a x = y) (hJ : rl J y = y') (hI : rl I x = x') (hb : rl b x' = y')
    (z : HomotopyGroup N |X.right| x) :
    hgMap (rl J) hJ (hgMap (rl a) ha z) = hgMap (rl b) hb (hgMap (rl I) hI z) := by
  have key : ∀ w : |X.right|, rl J (rl a w) = rl b (rl I w) := by
    intro w
    change (SSet.toTop.map J.right) ((SSet.toTop.map a.right) w) =
      (SSet.toTop.map b.right) ((SSet.toTop.map I.right) w)
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Under.comp_right, ← Under.comp_right, hsq]
  induction z using Quotient.inductionOn with | h q => ?_
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  ext t
  exact key (q.1 t)

/-- The level map of `U f` is the realization of the level `f_n`. -/
lemma lev_eq {W W' : SymmetricSpectrum} (f : W ⟶ W') (n m : ℕ)
    (y : HomotopyGroup (Fin m) |PtSSet.toSSet.obj ((forgetSeq.obj W).E n)| ((forgetSeq.obj W).rb n)) :
    lev (forgetSeq.map f) n m y =
      hgMap (rl ((evSpectrum n).map f)) (by rw [rb_eq, rb_eq]; exact rmap_base _) y := by
  induction y using Quotient.inductionOn with | h q => rfl

/-- **Level form**: through the level formula, `π_m` of `[F₁d, Z]` at level `n` is `Map_*(d, Z_{1+n})_*`. -/
theorem levCmp_lev {L L' : PointedSSet.{0}} (d : L' ⟶ L) (Z : SymmetricSpectrum) (n m : ℕ)
    (y : HomotopyGroup (Fin m) |PtSSet.toSSet.obj ((forgetSeq.obj ((ihom ((freeSpectrum 1).obj L)).obj Z)).E n)|
      ((forgetSeq.obj ((ihom ((freeSpectrum 1).obj L)).obj Z)).rb n)) :
    levCmp L' Z n m (lev (forgetSeq.map ((pre ((freeSpectrum 1).map d)).app Z)) n m y) =
      hgMap (preC d ((evSpectrum (1 + n)).obj Z)) (preC_base _ _) (levCmp L Z n m y) := by
  rw [lev_eq]
  exact hgMap_square _ _ _ _ (pre_free_level d Z n) _ _ _ _ y

/-! ### The degree-`s` polygon map on stable groups -/

section Scalar

variable (s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hZ : J.rlp (terminal.from Z))

/-- `D = [F₁d_s, Z] : [F₁C, Z] ⟶ [F₁C_s, Z]`. -/
abbrev Dmap (Z : SymmetricSpectrum) : (ihom F1C).obj Z ⟶ (ihom ((freeSpectrum 1).obj (Cpoly s hs))).obj Z :=
  (pre ((freeSpectrum 1).map (dPoly s hs))).app Z

/-- `A = [F₁a_s, Z] : [F₁C, Z] ⟶ [F₁C_s, Z]`. -/
abbrev Amap (Z : SymmetricSpectrum) : (ihom F1C).obj Z ⟶ (ihom ((freeSpectrum 1).obj (Cpoly s hs))).obj Z :=
  (pre ((freeSpectrum 1).map (aPoly s hs))).app Z

lemma omega_of_rlp_J {W : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) :
    IsLevelKan W ∧ IsOmegaSpectrum W :=
  (rlp_genJ_terminal_iff_omega W).1 hW

lemma rlp_J_ihom_free (K : PointedSSet.{0}) {W : SymmetricSpectrum} (hW : J.rlp (terminal.from W)) :
    J.rlp (terminal.from ((ihom ((freeSpectrum 1).obj K)).obj W)) :=
  rlp_J_ihom_of_cof (free_cof_initial 1 K) hW

lemma lev_pow {W W' : SymmetricSpectrum} (f : W ⟶ W') (n k : ℕ)
    (y : HomotopyGroup (Fin (k + 1)) |PtSSet.toSSet.obj ((forgetSeq.obj W).E n)| ((forgetSeq.obj W).rb n))
    (t : ℕ) : lev (forgetSeq.map f) n (k + 1) (y ^ t) = (lev (forgetSeq.map f) n (k + 1) y) ^ t :=
  (basedHomotopyGroupHom (Spectrum.realMap (forgetSeq.map f) n).f (Spectrum.realMap (forgetSeq.map f) n).map_pt).map_pow y t

include hZ in
/-- **Level identity**: `D_* y = A_* (y ^ s)` on `π_{k+1}` of level `n`. -/
theorem lev_dPoly_eq (n k : ℕ)
    (y : HomotopyGroup (Fin (k + 1)) |PtSSet.toSSet.obj ((forgetSeq.obj ((ihom F1C).obj Z)).E n)|
      ((forgetSeq.obj ((ihom F1C).obj Z)).rb n)) :
    lev (forgetSeq.map (Dmap s hs Z)) n (k + 1) y = lev (forgetSeq.map (Amap s hs Z)) n (k + 1) (y ^ s) := by
  obtain ⟨hK, hΩ⟩ := omega_of_rlp_J hZ
  apply levCmp_injective (Cpoly s hs) Z n (k + 1)
  rw [levCmp_lev, levCmp_lev]
  have hp : levCmp PointedSSet.circle Z n (k + 1) (y ^ s) = (levCmp PointedSSet.circle Z n (k + 1) y) ^ s :=
    StableAdams.ConnectiveComplexKTheory.SymStab.hgMap_pow k _ _ y s
  rw [hp]
  exact dPoly_pre_eq_aPoly_pre_pow_level (1 + n) s hs hK hΩ k _

include hZ in
/-- **`π_q([F₁d_s, Z]) = s • π_q([F₁a_s, Z])`** on every stable group of `U [F₁C, Z]`. -/
theorem stable_dPoly_eq_smul (q : ℤ) (x : (forgetSeq.obj ((ihom F1C).obj Z)).stableHomotopyGroup q) :
    Spectrum.stableHomotopyGroupMap (forgetSeq.map (Dmap s hs Z)) q x =
      s • Spectrum.stableHomotopyGroupMap (forgetSeq.map (Amap s hs Z)) q x := by
  obtain ⟨-, hΩ⟩ := omega_of_rlp_J (rlp_J_ihom_free PointedSSet.circle hZ)
  obtain ⟨n, k, rfl⟩ : ∃ n k : ℕ, orderedDegree n (k + 1) = q :=
    ⟨(1 - q).toNat, (q + (1 - q).toNat - 1).toNat, by simp [orderedDegree]; omega⟩
  obtain ⟨y, rfl⟩ := (levelToOrdered_bijective hΩ n (k + 1)).2 x
  rw [levelToOrdered_natural, levelToOrdered_natural, lev_dPoly_eq s hs hZ, lev_pow]
  exact levelToOrdered_pow _ n k _ s

include hZ in
/-- **`π_q([F₁a_s, Z])` is bijective.** -/
theorem stable_aPoly_bijective (q : ℤ) :
    Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (Amap s hs Z)) q) := by
  obtain ⟨hK, hΩZ⟩ := omega_of_rlp_J hZ
  obtain ⟨-, hΩ⟩ := omega_of_rlp_J (rlp_J_ihom_free PointedSSet.circle hZ)
  obtain ⟨-, hΩs⟩ := omega_of_rlp_J (rlp_J_ihom_free (Cpoly s hs) hZ)
  obtain ⟨n, k, rfl⟩ : ∃ n k : ℕ, orderedDegree n (k + 1) = q :=
    ⟨(1 - q).toNat, (q + (1 - q).toNat - 1).toNat, by simp [orderedDegree]; omega⟩
  have hlev : Function.Bijective (lev (forgetSeq.map (Amap s hs Z)) n (k + 1)) := by
    have e : levCmp (Cpoly s hs) Z n (k + 1) ∘ lev (forgetSeq.map (Amap s hs Z)) n (k + 1) =
        hgMap (preC (aPoly s hs) ((evSpectrum (1 + n)).obj Z)) (preC_base _ _) ∘
          levCmp PointedSSet.circle Z n (k + 1) := funext fun y => levCmp_lev _ Z n (k + 1) y
    have hr : Function.Bijective (hgMap (N := Fin (k + 1)) (preC (aPoly s hs) ((evSpectrum (1 + n)).obj Z))
        (preC_base _ _)) := hgMap_bijective_of_weak (aPoly_pre_weak (1 + n) s hs hK hΩZ) _ k
    have h2 := hr.comp (levCmp_bijective PointedSSet.circle Z n (k + 1))
    rw [← e] at h2
    exact (Function.Bijective.of_comp_iff' (levCmp_bijective (Cpoly s hs) Z n (k + 1)) _).1 h2
  have e : Spectrum.stableHomotopyGroupMap (forgetSeq.map (Amap s hs Z)) (orderedDegree n (k + 1)) ∘
      levelToOrdered _ n (k + 1) = levelToOrdered _ n (k + 1) ∘ lev (forgetSeq.map (Amap s hs Z)) n (k + 1) :=
    funext fun y => levelToOrdered_natural _ n (k + 1) y
  have h3 := (levelToOrdered_bijective hΩs n (k + 1)).comp hlev
  rw [← e] at h3
  exact (Function.Bijective.of_comp_iff _ (levelToOrdered_bijective hΩ n (k + 1))).1 h3

end Scalar

end StableAdams.PLocalPicardGroup.LocalSphere
