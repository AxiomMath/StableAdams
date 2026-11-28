module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.ConstantDegeneracyBarReduction
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HammockWordReduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant-degree hammock degeneracy comparison, separate universes

`constant_degree_hammock_degeneracy_weak_comparison_univ2`, for `M : Type u` with
`[Category.{v} M]`: the constant-`q`-simplex hammock map is weak, together with the intermediate
conjuncts (`N Z_0 → N Z_q` is weak, the reduction square commutes strictly with both reductions
weak, the bar constant map is weak and corresponds under the isomorphisms `barE` to the constant
map at the end of the roof/bar zigzag), assembled from the constructions of
`UniverseGeneralHammockComparison.ConstDegU`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ResBar StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.ConstDegU in
/-- **`constant-degree-hammock-degeneracy-weak-comparison`.** For the stipulated simplicial model
category (simplicial model data `D`, ordinary functorial factorizations `ffd₁, ffd₂`), `C = 𝓜_cf`
with the strictly constant markings `W_q = Wq (Wc M) q`, every `q` and bifibrant `X, Y`: the
actual constant-`q`-simplex map `H(C_0, W_0)(X, Y) → H(C_q, W_q)(X, Y)` is weak; `N Z_0 → N Z_q`
is weak; the reduction square commutes strictly with both reductions weak; the bar constant map is
weak and is the end of the roof/bar zigzag under the identification `barE`. -/
theorem constant_degree_hammock_degeneracy_weak_comparison_univ2 {M : Type u} [Category.{v} M]
    [ModelCategory M] [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]
    [SimplicialCategory M]
    (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
    (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
    (D : SimplicialModelData M) :
    ∀ (q : ℕ) (X Y : McfS M),
      SSetW.IsWeakEquivalence
        (homMap (opF (toZeroD q)) (opF_rel (Wc M) (toZeroD q)) (toDeg 0 X) (toDeg 0 Y)) ∧
      SSetW.IsWeakEquivalence ((NZ (TFc M) (TCc M) X Y).map (toZeroD q).op) ∧
      (NZ (TFc M) (TCc M) X Y).map (toZeroD q).op ≫ r (hTF (M := M)) (hTC (M := M)) q =
        r (hTF (M := M)) (hTC (M := M)) 0 ≫
          homMap (opF (toZeroD q)) (opF_rel (Wc M) (toZeroD q)) (toDeg 0 X) (toDeg 0 Y) ∧
      SSetW.IsWeakEquivalence (r (hTF (M := M)) (hTC (M := M)) 0 :
        nerve (Roof (TFc M) (TCc M) X Y 0) ⟶ hom (Wq (Wc M) 0) (toDeg 0 X) (toDeg 0 Y)) ∧
      SSetW.IsWeakEquivalence (r (hTF (M := M)) (hTC (M := M)) q :
        nerve (Roof (TFc M) (TCc M) X Y q) ⟶ hom (Wq (Wc M) q) (toDeg q X) (toDeg q Y)) ∧
      SSetW.IsWeakEquivalence (constMap X Y q) ∧
      (StrongCotensorPrefixRefinement.RoofBar.Xfam (TFc M) (TCc M) X Y ⋙ MixedVarianceBarComparison.MixedData.n₁₁).map (toZeroD q).op ≫
          barE X Y q = barE X Y 0 ≫ constMap X Y q ∧
      IsIso (barE X Y 0) ∧ IsIso (barE X Y q) := fun q X Y =>
  ⟨weak_const_hammock X Y ffd₁ ffd₂ D q, weak_NZ_const X Y ffd₁ ffd₂ D q, r_square q X Y,
    ((StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2 D).1 0 X Y).1,
    ((StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2 D).1 q X Y).1,
    constMap_weak ffd₁ ffd₂ X Y D q, barE_const X Y q, inferInstance, inferInstance⟩

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison
