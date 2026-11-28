module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.ColumnInsertion
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.CompressionBaseCase
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.BackwardCrossing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial compression of a fixed hammock word

Fix the stipulated simplicial model data `D`
on `M`, `C = 𝓜_cf`, `q`, bifibrant `X, Y` and a signed word `w`; let
`𝒵_{q,w}(X, Y) = Z_w(C_q, W_q; X, Y)` (`ReducedFreeAlgebraMonad.MixedConv.Wq`, all backward and vertical arrows in
`W_q`).

The roof is built by reading the word from left to right, starting from the identity roof at
`X` (three identity columns inserted in front of the word, `initDat`), and maintaining a roof
`X ←p U →f V ←i A` with `p` a constant trivial fibration and `i` a constant trivial cofibration
(`RP`):

* a forward letter `g : A → B` uses the tensor completion of `(i, g)` (`mkFwd`);
* a backward letter `w : B → A` factors `w i = j p'` functorially and pulls the parameter arrow
  back across `p'` by the cotensor completion (`mkBwd`);

each crossing is a finite zigzag of `Δ[1]`-cylinders of normalization maps
(`HD.fwd_zigzag`, `HD.bwd_zigzag`: identity insertions, the crossing prism, and composition or
expansion of columns), and at the end the hammock of the exact word `- + -` is read as a
retained roof (`base_case`, `RoofWordNormalization.RoofNorm.normMap_ι_eq_r`).

* **`fixed_word_parameter_roof_compression`**: there is a functor
  `R : 𝒵_{q,w}(X, Y) ⥤ Z_q(X, Y)` (`StrictSequentialSpectrumModel.RoofConv.Roof`) and a finite zigzag of actual
  `Δ[1]`-cylinders between the word-reduction map `normMap` on nerves and `r_q ∘ N R`.

Only the fixed word is treated; no compatibility of `R` with contractions, other presentations
or the `q`-operators is asserted.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q : ℕ} {X Y : McfS M}

/-! ### One crossing -/

include D in
theorem step {𝒞 : Type (max u v)} [Category.{v} 𝒞] (b : Bool) (τ : SWord)
    (Dd : Dat (Wq' q) 𝒞 (cat (H4 b) τ) (toDeg q X) (toDeg q Y)) (hR : RP q X Y Dd) :
    ∃ Dd' : Dat (Wq' q) 𝒞 (cat mpm τ) (toDeg q X) (toDeg q Y), RP q X Y Dd' ∧
      ZigzagHomotopic (nerveMap (mkF Dd) ≫ normMap (Wq' q) (cat (H4 b) τ) _ _)
        (nerveMap (mkF Dd') ≫ normMap (Wq' q) (cat mpm τ) _ _) := by
  cases b
  · exact ⟨f'Dat (mkBwd D Dd hR), RP_f'Dat D Dd hR, bwd_zigzag Dd (mkBwd D Dd hR)⟩
  · exact ⟨fDat Dd (mkFwd D Dd hR), RP_fDat D Dd hR, fwd_zigzag Dd (mkFwd D Dd hR)⟩

/-! ### The induction over the remaining letters -/

include D in
theorem compress {𝒞 : Type (max u v)} [Category.{v} 𝒞] (n : ℕ) :
    ∀ (σ : Fin n → Bool) (Dd : Dat (Wq' q) 𝒞 (cat mpm ⟨n, σ⟩) (toDeg q X) (toDeg q Y)),
      RP q X Y Dd → ∃ R : 𝒞 ⥤ Roof (TFc M) (TCc M) X Y q,
        ZigzagHomotopic (nerveMap (mkF Dd) ≫ normMap (Wq' q) (cat mpm ⟨n, σ⟩) _ _)
          (nerveMap R ≫ r (hTF (M := M)) (hTC (M := M)) q) := by
  induction n with
  | zero =>
    intro σ Dd hR
    obtain ⟨R, hRe⟩ := base_case (castDat (shape_zero σ) Dd) (RP_cast _ hR)
    refine ⟨R, ?_⟩
    rw [← normMap_castDat (shape_zero σ) Dd, hRe]
    exact Relation.EqvGen.refl _
  | succ n ih =>
    intro σ Dd hR
    obtain ⟨Dd', hR', hz⟩ := step D (σ 0) _ (castDat (shape_succ n σ) Dd) (RP_cast _ hR)
    obtain ⟨R, hRz⟩ := ih (fun r => σ r.succ) Dd' hR'
    refine ⟨R, Relation.EqvGen.trans _ _ _ ?_ hRz⟩
    rw [← normMap_castDat (shape_succ n σ) Dd]
    exact hz

/-! ### The identity roof -/

/-- `(-)`. -/
def H1 : SWord := ⟨1, ![false]⟩

/-- `(- +)`. -/
def H2 : SWord := ⟨2, ![false, true]⟩

variable (w : SWord)

/-- Insert `-` in front: `w → (-) w`. -/
def I1 : Ins w (cat H1 w) where
  m := 0
  hm := Nat.zero_le _
  hn := by show 1 + w.n = w.n + 1; omega
  sgn j := by
    rw [tail_s H1 _ (by simp only [H1]; split_ifs <;> omega)]
    congr 1

/-- Insert `+`: `(-) w → (- +) w`. -/
def I2 : Ins (cat H1 w) (cat H2 w) where
  m := 1
  hm := by show 1 ≤ 1 + w.n; omega
  hn := by show 2 + w.n = 1 + w.n + 1; omega
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 1 + w.n at hk
    by_cases h0 : k = 0
    · subst h0
      rw [s_lt H2 _ (by simp [H2]), s_lt H1 _ (by simp [H1])]
      rfl
    · rw [tail_s H2 _ (by simp only [H2]; split_ifs <;> omega),
        tail_s H1 _ (by show 1 ≤ k; omega)]
      congr 1; ext; simp only [H1, H2]; split_ifs <;> omega

/-- Insert `-`: `(- +) w → (- + -) w`. -/
def I3 : Ins (cat H2 w) (cat mpm w) where
  m := 2
  hm := by show 2 ≤ 2 + w.n; omega
  hn := by show 3 + w.n = 2 + w.n + 1; omega
  sgn j := by
    obtain ⟨k, hk⟩ := j
    change k < 2 + w.n at hk
    by_cases h2 : k < 2
    · rw [s_lt mpm _ (by simp only [mpm]; split_ifs <;> omega), s_lt H2 _ (by simpa [H2] using h2)]
      interval_cases k <;> rfl
    · rw [tail_s mpm _ (by simp only [mpm]; split_ifs <;> omega),
        tail_s H2 _ (by show 2 ≤ k; omega)]
      congr 1; ext; simp only [mpm, H2]; split_ifs <;> omega

/-- The identity roof in front of the word: `X ←1 X →1 X ←1 X ⋯`. -/
def initDat {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ Ham (Wq' q) w (toDeg q X) (toDeg q Y)) :
    Dat (Wq' q) 𝒞 (cat mpm w) (toDeg q X) (toDeg q Y) :=
  insDat (I3 w) (insDat (I2 w) (insDat (I1 w) (dataOf F)))

lemma constIn_eqToHom {P : MorphismProperty (McfS M)}
    (hid : ∀ {a b : McfS M} (h : a = b), P (eqToHom h)) {a b : Deg (McfS M) q} (h : a = b) :
    constIn q P (eqToHom h) :=
  ⟨eqToHom (show unDeg a = unDeg b from h), hid _, by subst h; simp; rfl⟩

lemma RP_initDat {𝒞 : Type*} [Category 𝒞] (F : 𝒞 ⥤ Ham (Wq' q) w (toDeg q X) (toDeg q Y)) :
    RP q X Y (initDat w F) := by
  intro A h0 h2 s0 s2
  refine ⟨?_, ?_⟩
  · refine constIn_congr (insDat_cb_ne _ _ _ _ _ (show (0 : ℕ) ≠ 2 by omega)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_congr (insDat_cb_ne _ _ _ _ _
      (show (if (0 : ℕ) < 2 then 0 else 0 - 1) ≠ 1 by decide)) ?_
    refine constIn_conj ?_ _ _
    refine constIn_congr (insDat_cb_eq _ _ _ _ _
      (show (if (if (0 : ℕ) < 2 then 0 else 0 - 1) < 1 then (if (0 : ℕ) < 2 then 0 else 0 - 1)
        else (if (0 : ℕ) < 2 then 0 else 0 - 1) - 1) = 0 by decide)) ?_
    exact constIn_eqToHom TFc_eqToHom _
  · refine constIn_congr (insDat_cb_eq _ _ _ _ _ (show (2 : ℕ) = 2 from rfl)) ?_
    exact constIn_eqToHom TCc_eqToHom _

lemma zigzag_initDat {𝒞 : Type (max u v)} [Category.{v} 𝒞]
    (F : 𝒞 ⥤ Ham (Wq' q) w (toDeg q X) (toDeg q Y)) :
    ZigzagHomotopic (nerveMap F ≫ normMap (Wq' q) w _ _)
      (nerveMap (mkF (initDat w F)) ≫ normMap (Wq' q) (cat mpm w) _ _) := by
  have e0 := normMap_wordMap (W := Wq' q) (I1 w).map (mkF (dataOf F))
  have c1 := cyl_normMap (insHom (I1 w) (dataOf F))
  have e1 := normMap_wordMap (W := Wq' q) (I2 w).map (mkF (insDat (I1 w) (dataOf F)))
  have c2 := cyl_normMap (insHom (I2 w) (insDat (I1 w) (dataOf F)))
  have e2 := normMap_wordMap (W := Wq' q) (I3 w).map
    (mkF (insDat (I2 w) (insDat (I1 w) (dataOf F))))
  have c3 := cyl_normMap (insHom (I3 w) (insDat (I2 w) (insDat (I1 w) (dataOf F))))
  have h0 : nerveMap F ≫ normMap (Wq' q) w (toDeg q X) (toDeg q Y) =
      nerveMap (mkF (dataOf F)) ≫ normMap (Wq' q) w (toDeg q X) (toDeg q Y) := by
    rw [mkF_dataOf]
  rw [h0, ← e0]
  refine (Relation.EqvGen.rel _ _ c1).trans _ _ _ ?_
  rw [← e1]
  refine (Relation.EqvGen.rel _ _ c2).trans _ _ _ ?_
  rw [← e2]
  exact Relation.EqvGen.rel _ _ c3

/-! ### The compression -/

include D in
/-- For every fixed signed word `w` there is a
functor `R_{q,w} : 𝒵_{q,w}(X, Y) ⥤ Z_q(X, Y)` and a finite natural zigzag of hammock prisms
(actual `Δ[1]`-cylinders of maps of simplicial sets) between the word-reduction map on nerves and
`r_q ∘ N R_{q,w}`. -/
theorem fixed_word_parameter_roof_compression (w : SWord) :
    ∃ R : ReducedFreeAlgebraMonad.MixedConv.Wq (Wc M) q w (toDeg q X) (toDeg q Y) ⥤
        Roof (TFc M) (TCc M) X Y q,
      ZigzagHomotopic (normMap (DegreewiseHammockComparison.Hammock.Wq (Wc M) q) w (toDeg q X) (toDeg q Y))
        (nerveMap R ≫ r (hTF (M := M)) (hTC (M := M)) q) := by
  obtain ⟨R, hR⟩ := compress D w.n w.s (initDat w (𝟭 _)) (RP_initDat w (𝟭 _))
  refine ⟨R, Relation.EqvGen.trans _ _ _ ?_ hR⟩
  have h := zigzag_initDat w (𝟭 (ReducedFreeAlgebraMonad.MixedConv.Wq (Wc M) q w (toDeg q X) (toDeg q Y)))
  exact h

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC
