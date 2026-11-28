module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.WordNormalization
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.PositionwiseFunctor
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HeadWords
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.ForwardCrossingPrism
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Roof compression in `(𝓜_cf)_q`: casts, the roof condition and the base case

For `C = (𝓜_cf)_q`
(`Deg (McfS M) q`) with `W_q` the constant ordinary weak maps:

* `RP`: the roof condition on position data of a word `(- + - ⋯)`: constant trivial fibration
  at position `0`, constant trivial cofibration at position `2`;
* `castDat`: transport of data along an equality of words, preserving `RP` and the
  normalization maps;
* `shape_succ`, `shape_zero`: `(- + -)(b σ) = (- + - b) σ` and `(- + -)() = (- + -)`;
* `base_case`: for data of the exact word `- + -` with the roof condition, the normalization map
  is `r_q ∘ N R` for the functor `R` reading the hammocks as retained roofs.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

/-! ### Words -/

lemma sword_ext {a b : SWord} (hn : a.n = b.n)
    (hs : ∀ i (h₁ : i < a.n) (h₂ : i < b.n), a.s ⟨i, h₁⟩ = b.s ⟨i, h₂⟩) : a = b := by
  obtain ⟨an, as⟩ := a
  obtain ⟨bn, bs⟩ := b
  simp only at hn
  subst hn
  congr
  funext i
  exact hs i.1 i.2 i.2

lemma shape_succ (n : ℕ) (σ : Fin (n + 1) → Bool) :
    cat mpm ⟨n + 1, σ⟩ = cat (H4 (σ 0)) ⟨n, fun r => σ r.succ⟩ := by
  refine sword_ext (by simp [cat, mpm, H4]; omega) fun i h₁ h₂ => ?_
  by_cases hi : i < 3
  · rw [s_lt mpm _ hi, s_lt (H4 (σ 0)) _ (show i < 4 by omega)]
    interval_cases i <;> rfl
  · by_cases h3 : i = 3
    · subst h3
      rw [tail_s mpm ⟨3, h₁⟩ (show 3 ≤ 3 by omega), s_lt (H4 (σ 0)) ⟨3, h₂⟩ (show 3 < 4 by omega)]
      rfl
    · rw [tail_s mpm ⟨i, h₁⟩ (show 3 ≤ i by omega), tail_s (H4 (σ 0)) ⟨i, h₂⟩ (show 4 ≤ i by omega)]
      change σ _ = σ _
      congr 1; ext; simp [mpm, H4]; omega

lemma shape_zero (σ : Fin 0 → Bool) : cat mpm ⟨0, σ⟩ = mpm := by
  refine sword_ext rfl fun i h₁ h₂ => ?_
  exact s_lt mpm _ (by simpa [mpm] using h₂)

/-! ### Transport of data -/

variable {C : Type*} [Category C] {W : MorphismProperty C} [W.IsMultiplicative]

/-- Data along an equality of words. -/
def castDat {𝒞 : Type*} [Category 𝒞] {s s' : SWord} (h : s = s') {x y : C}
    (Dd : Dat W 𝒞 s x y) : Dat W 𝒞 s' x y := h ▸ Dd

lemma normMap_castDat {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
    {𝒞 : Type (max u v)} [Category.{v} 𝒞] {s s' : SWord} (h : s = s') {x y : C}
    (Dd : Dat W 𝒞 s x y) :
    nerveMap (mkF (castDat h Dd)) ≫ normMap W s' x y = nerveMap (mkF Dd) ≫ normMap W s x y := by
  subst h; rfl

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

namespace StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.HSplit
  StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (q : ℕ) (X Y : McfS M)

/-- `W_q` for `𝓜_cf`: the constant simplices of ordinary weak maps. -/
abbrev Wq' : MorphismProperty (Deg (McfS M) q) := DegreewiseHammockComparison.Hammock.Wq (Wc M) q

/-- **The roof condition** on position data of a word `(- ? - ⋯)`: a constant trivial fibration at
position `0` and a constant trivial cofibration at position `2`. -/
def RP {𝒞 : Type*} [Category 𝒞] {s : SWord} (Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)) :
    Prop :=
  ∀ A (h0 : 0 < s.n) (h2 : 2 < s.n) (s0 : s.s ⟨0, h0⟩ = false) (s2 : s.s ⟨2, h2⟩ = false),
    constIn q (TFc M) (Dd.cb A ⟨0, h0⟩ s0) ∧ constIn q (TCc M) (Dd.cb A ⟨2, h2⟩ s2)

variable {q X Y}

lemma RP_cast {𝒞 : Type*} [Category 𝒞] {s s' : SWord} (h : s = s')
    {Dd : Dat (Wq' q) 𝒞 s (toDeg q X) (toDeg q Y)} (hR : RP q X Y Dd) :
    RP q X Y (castDat h Dd) := by
  subst h; exact hR

/-- **The base case**: for data of the exact word `- + -` with the roof condition, the
normalization map is `r_q ∘ N R` for the functor reading the hammocks as retained roofs. -/
theorem base_case {𝒞 : Type (max u v)} [Category.{v} 𝒞]
    (Dd : Dat (Wq' q) 𝒞 mpm (toDeg q X) (toDeg q Y)) (hR : RP q X Y Dd) :
    ∃ R : 𝒞 ⥤ Roof (TFc M) (TCc M) X Y q,
      nerveMap (mkF Dd) ≫ normMap (Wq' q) mpm (toDeg q X) (toDeg q Y) =
        nerveMap R ≫ r (hTF (M := M)) (hTC (M := M)) q := by
  let L : 𝒞 ⥤ ZH q X Y :=
    (roofProp (Wc M) (TFc M) (TCc M) q (toDeg q X) (toDeg q Y)).lift (mkF Dd) (fun A => by
      have h := hR A (by decide) (by decide) rfl rfl
      change constIn q (TFc M) ((mkH Dd A).G.map (bwdGen mpm ⟨0, by decide⟩ rfl)) ∧
        constIn q (TCc M) ((mkH Dd A).G.map (bwdGen mpm ⟨2, by decide⟩ rfl))
      exact ⟨(congrArg (fun g => constIn q (TFc M) g) (mkH_map_bwd Dd A _ _)).mpr h.1,
        (congrArg (fun g => constIn q (TCc M) g) (mkH_map_bwd Dd A _ _)).mpr h.2⟩)
  refine ⟨L ⋙ Phi13 q X Y, ?_⟩
  change (nerveMap L ≫ nerveMap (ιH q X Y)) ≫ _ = (nerveMap L ≫ nerveMap (Phi13 q X Y)) ≫ _
  rw [Category.assoc, Category.assoc, normMap_ι_eq_r]

end StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC
