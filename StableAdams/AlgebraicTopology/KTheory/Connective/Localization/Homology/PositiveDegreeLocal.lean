module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZero
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.Bockstein
public import StableAdams.AlgebraicTopology.SingularHomology.ULift
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.LevelOneUnit
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.SingularComplex
import StableAdams.AlgebraicTopology.KTheory.Telescope.LowHomology
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.UniverseZero.RectificationHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Positive-degree locality of the homology of the corrected `𝒫_p`-localizations

* `hZlZc`: `H_n(K; ULift ℤ) ≃+ H_n(K; ℤ)` (the coefficient bridge);
* **`isLocal_H_pU`**: for good `K`, `H_{k+1}(𝒫_p K; ℤ)` is `SP(p)`-local (`pU_endpoint_general`,
  `posLocal_sing`);
* `isLocal_dfinsupp`: finitely supported sums of local groups are local;
* **`isLocal_H_locV_pU`**: if every rank fibre of `A(𝟏)` is good, `H_{k+1}(locV r 𝒫_p (𝟏); ℤ)` is `SP(p)`-local
  (`fibSigmaIso`, `sigmaH_isColimit`, `cofanPtAddEquivDFinsupp`, `facV_weak`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
  StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SerreLocal
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-- `H_n(K; ULift ℤ) ≃+ H_n(K; ℤ)`. -/
def hZlZc (K : SSet.{0}) (n : ℕ) : (K.homology Zl.{0} n : ModuleCat (ULift.{0} ℤ)) ≃+ (K.homology Zc n : ModuleCat ℤ) :=
  (homologyMapIsoF (forget₂ (ModuleCat.{0} (ULift.{0} ℤ)) AddCommGrpCat.{0}) K Zl.{0} n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (((SSet.chainComplexFunctor AddCommGrpCat.{0}).mapIso
        ((AddEquiv.ulift : ULift.{0} ℤ ≃+ ℤ).toAddCommGrpIso)).app K) ≪≫
    (homologyMapIsoF (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}) K Zc n).symm).addCommGroupIsoToAddEquiv

variable (p : ℕ) [Fact p.Prime]

/-- **Positive-degree integral homology of `𝒫_p K` is `SP(p)`-local** for good `K`. -/
theorem isLocal_H_pU (K : SSet.{0}) (hK : HasGoodFib K) (k : ℕ) :
    @LocalizationCalculus.IsLocal ℤ _ (ArithmeticFracture.SP p) (((pUFunctor p).obj K).homology Zc (k + 1) : ModuleCat ℤ)
      _ (AddCommGroup.toIntModule _) := by
  obtain ⟨⟨x⟩, hsc, hH⟩ := hK
  obtain ⟨-, hSC, hloc⟩ := pU_endpoint_general p K x hH
  have h := (posLocal_sing p (PUp p K) _ hloc).2 k
  exact isLocal_of_addEquiv (hZlZc _ (k + 1)) h

/-- **Finitely supported sums of local groups are local.** -/
theorem isLocal_dfinsupp {ι : Type} [DecidableEq ι] (Z : ι → Type) [∀ i, AddCommGroup (Z i)] (S : Submonoid ℤ)
    (h : ∀ i, @LocalizationCalculus.IsLocal ℤ _ S (Z i) _ (AddCommGroup.toIntModule _)) :
    @LocalizationCalculus.IsLocal ℤ _ S (Π₀ i, Z i) _ (AddCommGroup.toIntModule _) := by
  intro s hs
  refine ⟨fun x y e => DFinsupp.ext fun i => (h i s hs).1 ?_, fun y => ?_⟩
  · have := congrArg (fun z : Π₀ i, Z i => z i) e
    simpa using this
  · let g : ∀ i, Z i → Z i := fun i => Function.surjInv (h i s hs).2
    have hg0 : ∀ i, g i 0 = 0 := fun i => (h i s hs).1 (by
      change s • g i 0 = s • (0 : Z i)
      rw [Function.surjInv_eq (h i s hs).2, smul_zero])
    refine ⟨DFinsupp.mapRange g hg0 y, DFinsupp.ext fun i => ?_⟩
    change s • (DFinsupp.mapRange g hg0 y) i = y i
    rw [DFinsupp.mapRange_apply]
    exact Function.surjInv_eq (h i s hs).2 (y i)

/-- **Positive-degree integral homology of the corrected `𝒫_p`-localization at level one is `SP(p)`-local.** -/
theorem isLocal_H_locV_pU {M : Type} [AddCommMonoid M] {A : GammaSpace.{0}} (r : A ⟶ gammaSpace M)
    (hG : ∀ w, HasGoodFib (fib r (FinPt.of 1) w)) (k : ℕ) :
    @LocalizationCalculus.IsLocal ℤ _ (ArithmeticFracture.SP p)
      ((PtSSet.toSSet.obj ((locV r (pUFunctor p)).obj.obj (FinPt.of 1))).homology Zc (k + 1) : ModuleCat ℤ)
      _ (AddCommGroup.toIntModule _) := by
  classical
  let X := fib (locRankV r (pUFunctor p)) (FinPt.of 1)
  have e1 : ((PtSSet.toSSet.obj ((locV r (pUFunctor p)).obj.obj (FinPt.of 1))).homology Zc (k + 1) : ModuleCat ℤ) ≃+
      ((SigmaSS X).homology Zc (k + 1) : ModuleCat ℤ) :=
    have := RectBar.isIso_homologyMap_of_weak (fibSigmaIso (locRankV r (pUFunctor p)) (FinPt.of 1)).hom
      (SSetW.isWeakEquivalence_of_isIso _) (k + 1)
    (asIso (SSet.homologyMap (fibSigmaIso (locRankV r (pUFunctor p)) (FinPt.of 1)).hom Zc (k + 1))).toLinearEquiv.toAddEquiv
  have e2 := cofanPtAddEquivDFinsupp (sigmaH_isColimit ℤ X (k + 1))
  refine isLocal_of_addEquiv (e1.trans e2).symm (isLocal_dfinsupp _ _ fun w => ?_)
  have hw := facV_weak r (pUFunctor p) (FinPt.of 1) (contractible_pU_ptS p) w
  have := RectBar.isIso_homologyMap_of_weak _ hw (k + 1)
  exact isLocal_of_addEquiv (asIso (SSet.homologyMap (facV r (pUFunctor p) (FinPt.of 1) w) Zc (k + 1))).toLinearEquiv.toAddEquiv
    (isLocal_H_pU p _ (hG w) k)

/-- Locality in the module-scalar form used by `seqData_of_loc`. -/
theorem bij_of_isLocal {S : Submonoid ℤ} {B : ModuleCat.{0} ℤ}
    (h : @LocalizationCalculus.IsLocal ℤ _ S B _ (AddCommGroup.toIntModule _)) :
    ∀ s ∈ S, Function.Bijective (fun b : B => s • b) := by
  intro s hs
  have e : (fun b : B => s • b) = (fun b : B => @HSMul.hSMul ℤ B B (@instHSMul ℤ B (AddCommGroup.toIntModule B).toSMul) s b) :=
    funext fun b => (int_smul_eq_zsmul (AddCommGroup.toIntModule B) s b).symm
  rw [e]
  exact h s hs

end StableAdams.AlgebraicPermutativeCategories.RankLocal
