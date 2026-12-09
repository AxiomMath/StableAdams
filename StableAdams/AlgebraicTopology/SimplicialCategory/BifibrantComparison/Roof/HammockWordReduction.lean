module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HammockEquivalence
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.Compression
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.Equivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.NormalizedReductionUniversePolymorphic
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The parameterized roof-hammock word assembly at separate universes

The parameterized roof-hammock word assembly for `M : Type u` with `Category.{v} M`,
with hypotheses `ModelCategory M`, `SimplicialCategory M` and the
stipulated simplicial model data `D : SimplicialModelData M`, for the maps (the actual
reduction `r_q : N Z_q(X, Y) ⟶ H(C_q, W_q)(X, Y)` of `StrictSequentialSpectrumModel.RoofConv.r`, the normalization
`normMap (Wq (Wc M) q) mpm`, the restricted-end inclusion `ιH`, `Phi13`, `Psi13`).
The hammock simplicial sets live in `SSet.{max u v}`.

The proof uses the normalized-reduction theorem
`UniverseGeneralHammockComparison.NRU.two_sided_word_calculus_actual_normalized_reduction_univ2`; every other ingredient
(`BackwardIdentityInsertion`, `RoofWordNormalization.RoofNorm`, `StandardLocalizationComparison.RoofEq`, `FixedWordRoofCompression.RC`, `StrictSequentialSpectrumModel.RoofConv`) is stated
for `Category.{v} M`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord
  StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv
  StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.RoofEq StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockColimit.WordNorm
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) (q : ℕ) (X Y : McfS M)

lemma mpm_eqU : StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR.mpm 1 = ReducedFreeAlgebraMonad.MixedConv.mpm :=
  StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR.sw_ext rfl fun k h1 h2 => by
    change decide (k ≠ 0 ∧ k ≠ 1 + 1) = ![false, true, false] ⟨k, h2⟩
    change k < 3 at h2
    interval_cases k <;> rfl

include D in
/-- **The two-sided insertion hypotheses for `(C_q, W_q)`**, from the backward-identity insertion
theorem. -/
theorem ins_weakU (i j : ℕ) (a b : Deg (McfS M) q) :
    SSetW.IsWeakEquivalence ((SignedWordHammockDiagram.SignedWord.A (Wq (Wc M) q) a b).map
      (StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR.insIns i j).map) := by
  obtain ⟨_, _, _, _, _, _, hw, _⟩ :=
    StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.parameterized_backward_identity_insertion_equivalence D q i j a b
  exact hw

include D in
/-- **The actual normalization `N 𝒲_q(- + -; X, Y) → H(C_q, W_q)(X, Y)` is weak.** -/
theorem normMap_weakU :
    SSetW.IsWeakEquivalence (normMap (Wq (Wc M) q) mpm (toDeg q X) (toDeg q Y)) :=
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.NRU.weak_normMap_congrU _ _ _ mpm_eqU
    (StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.NRU.two_sided_word_calculus_actual_normalized_reduction_univ2 _ _ _
      (ins_weakU D q))

include D in
/-- **`r_q` is a simplicial weak equivalence.** -/
theorem r_weakU :
    SSetW.IsWeakEquivalence (r (hTF (M := M)) (hTC (M := M)) q :
      nerve (Roof (TFc M) (TCc M) X Y q) ⟶ StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.hom (Wq (Wc M) q) (toDeg q X) (toDeg q Y)) := by
  have h : SSetW.IsWeakEquivalence
      (nerveMap (ιH q X Y) ≫ normMap (Wq (Wc M) q) mpm (toDeg q X) (toDeg q Y)) :=
    (weak_ιH D).comp (normMap_weakU D q X Y)
  rw [normMap_ι_eq_r] at h
  exact SSetW.IsWeakEquivalence.of_comp_right weak_Phi13 h

/-- For the stipulated simplicial model data `D`
on `M`, every `q ≥ 0` and bifibrant `X, Y` (objects of `𝓜_cf`), with the original strictly constant
marking `W_q`:

* the actual reduction `r_q : N Z_q(X, Y) ⟶ H(C_q, W_q)(X, Y)` is a simplicial weak equivalence;
* the global assembly: the actual normalization `N 𝒲_q(- + -; X, Y) → H(C_q, W_q)(X, Y)` is weak
  (from the two-sided insertion hypotheses given by the backward-identity insertion theorem),
  the actual restricted-end inclusion `ι` is weak, `N ι ≫ normMap = N Phi13 ≫ r_q` literally, and
  the reading `Phi13` of restricted hammocks as retained roofs has the inverse `N Psi13` up to
  finite zigzags of actual simplicial homotopies;
* `r_q` commutes strictly with every `q` operator;
* every fixed-word compression `R_{q,w}` has `r_q ∘ N R_{q,w}` joined to the word normalization by
  a finite zigzag of actual `Δ[1]`-cylinders (no strict word-index functoriality of the chosen
  compressions is asserted);
* the marked-only construction (ordinary completions, `R_m`) is compared with the parameterized
  inverse by the hybrid span: the `BackwardIdentityInsertion` statement `BwdInsTarget M`. -/
theorem parameterized_roof_hammock_word_assembly_univ2 (D : SimplicialModelData M) :
    (∀ (q : ℕ) (X Y : McfS M),
      SSetW.IsWeakEquivalence (r (hTF (M := M)) (hTC (M := M)) q :
        nerve (Roof (TFc M) (TCc M) X Y q) ⟶ StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock.hom (Wq (Wc M) q) (toDeg q X) (toDeg q Y)) ∧
      SSetW.IsWeakEquivalence (normMap (Wq (Wc M) q) mpm (toDeg q X) (toDeg q Y)) ∧
      SSetW.IsWeakEquivalence (nerveMap (ιH q X Y)) ∧
      nerveMap (ιH q X Y) ≫ normMap (Wq (Wc M) q) mpm (toDeg q X) (toDeg q Y) =
        nerveMap (Phi13 q X Y) ≫ r (hTF (M := M)) (hTC (M := M)) q ∧
      IsZigzagInverse (nerveMap (Phi13 q X Y)) (nerveMap (Psi13 q X Y)) ∧
      (∀ {p n : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q)
        (y : Fin (n + 1) ⥤ Roof (TFc M) (TCc M) X Y q),
        rWord (hTF (M := M)) (hTC (M := M)) (y ⋙ roofMap (TFc M) (TCc M) X Y θ) =
          (rWord (hTF (M := M)) (hTC (M := M)) y).map (opF θ) (opF_rel (Wc M) θ)) ∧
      (∀ w : SWord, ∃ R : ReducedFreeAlgebraMonad.MixedConv.Wq (Wc M) q w (toDeg q X) (toDeg q Y) ⥤
          Roof (TFc M) (TCc M) X Y q,
        ZigzagHomotopic (normMap (Wq (Wc M) q) w (toDeg q X) (toDeg q Y))
          (nerveMap R ≫ r (hTF (M := M)) (hTC (M := M)) q))) ∧
    BwdInsTarget M :=
  ⟨fun q X Y => ⟨r_weakU D q X Y, normMap_weakU D q X Y, weak_ιH D, normMap_ι_eq_r q X Y,
    phi13_zigzag.1, fun θ y => rWord_roofMap _ _ θ y,
    fun w => StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC.fixed_word_parameter_roof_compression D w⟩,
    StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.parameterized_backward_identity_insertion_equivalence D⟩

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU
