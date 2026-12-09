module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.FoldPair.PairEdge
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.RelNerve StableAdams.AlgebraicPermutativeCategories.PicardCore
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree

private abbrev Y (p : ℕ) := specY (WJp p)
private abbrev ell₁ (p : ℕ) :=
  (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _)).app (CoCart.pt 1)

theorem nativeUnaryHorizontal_isEquiv (p : ℕ) {A B : SObj CofSp 1}
    (i : A ≅ B) : IsEquivEdge ((nerve.edgeMk i.hom).map (ell₁ p)) := by
  change IsEquivEdge ((nerve.edgeMk i.hom).map (ell (WSD (n := 1) (WCW (WJp p)))))
  apply StableAdams.GammaSpaceHomotopyTheory.LocalizationSourceMap.ell_isEquivEdge
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  change WCW (WJp p) ((fib1 (C := CofSp)).map i.hom)
  exact WCW_iso (WJp p) _ (by infer_instance)

theorem nativePairSecondProjection_isEquiv (p : ℕ) (D : CofSp) {U V : CofSp}
    (a : U ⟶ V) (ha : WCW (WJp p) a) :
    IsEquivEdge ((nerve.edgeMk ((pushA pr1).map (pairRightMap D U V a))).map (ell₁ p)) := by
  let e := literalPairEdge p D a
  let j := (Y p).map pr1
  let f := (nerve.edgeMk ((pushA pr1).map (pairRightMap D U V a))).map (ell₁ p)
  apply (isEquivEdge_congr (e.map j) f (literalPairEdge_push p D a pr1)).1
  exact isEquivEdge_map j (literalPairEdge_isEquiv p D a ha)

theorem nativeFirstRectangle_remainingVertical_isEquiv (p : ℕ)
    (σ τ : ((Y p).obj (CoCart.pt 1)) _⦋2⦌)
    (hσ₀ : IsEquivEdge (SSet.Edge.mk' (((Y p).obj (CoCart.pt 1)).δ 0 σ)))
    (hτ₂ : IsEquivEdge (SSet.Edge.mk' (((Y p).obj (CoCart.pt 1)).δ 2 τ)))
    (hτ₀ : IsEquivEdge (SSet.Edge.mk' (((Y p).obj (CoCart.pt 1)).δ 0 τ)))
    (hd : ((Y p).obj (CoCart.pt 1)).δ 1 σ = ((Y p).obj (CoCart.pt 1)).δ 1 τ) :
    IsEquivEdge (SSet.Edge.mk' (((Y p).obj (CoCart.pt 1)).δ 2 σ)) := by
  have hτ₁ := (Core.edges_two_of_three τ).1 hτ₂ hτ₀
  exact (Core.edges_two_of_three σ).2.2 hσ₀ (hd.symm ▸ hτ₁)

end StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
