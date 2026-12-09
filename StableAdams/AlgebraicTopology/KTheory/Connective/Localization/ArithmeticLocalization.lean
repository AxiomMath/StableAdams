module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GeneralLinear
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Special
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.UnitaryInclusionFiberwise
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.PiZero
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankZeroFiber
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.PreservesWeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.QuotientWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Shift
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.PiZeroDetection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Binding the actual unpointed arithmetic localization `𝒫_p` into the componentwise construction

The localization is the functor `StableAdams.ArithmeticFractureSquare.ModP.pUFunctor p` with unit `varthetaNat p` (the
arithmetic homotopy pullback of rational and mod-`p` completion, defined on all maps).

Fibrewise forms of the generic results (hypotheses only on the actual rank fibres, not on all simplicial sets):

* **`isPiZeroBij_locRank_of_fib`**: the rank of `A_L` is bijective on components as soon as `L` of every nonzero-rank
  fibre is connected;
* **`locHom_weak_of_fib`**: `locHom φ` is levelwise weak as soon as `L` of every nonzero-rank fibre map is weak.

The actual `𝒫_p`:

* `HasGoodFib K`: a vertex, simply connected realization and finitely generated integral homology (the domain of
  `pU_endpoint_general`, `weq_pU_map_general`);
* **`isConnected_pU`**: `𝒫_p K` is connected for `K` good (`pU_endpoint_general`, `singularPiZeroEquiv`);
* **`hZ_KGeom_pU`**: the rank-zero hypothesis of `isSpecial_KLoc` holds for `𝒫_p` with no assumption
  (`weq_toPt_pU` on the weakly contractible rank-zero fibre);
* **`isPiZeroBij_kLocRank_pU`**, **`isIso_stableHomotopyGroupMap_kuLocToHZ_pU`**: when every
  nonzero-rank fibre of `KGeom` is good, the rank of `KLoc 𝒫_p` is bijective on components and the
  integral rank `kuLocToHZ` of `kuLoc 𝒫_p` is an isomorphism on `π₀`;
* **`klToBl_weak_pU`**: the localized unitary comparison `KLoc 𝒫_p ⟶ BLoc 𝒫_p` is levelwise weak when the nonzero-rank
  fibres of `KGeom` and `BGLnat` are good (`weq_pU_map_general`, `fibHom_inclΓ_weak`).
-/

open CategoryTheory Limits Opposite Simplicial HomologicalComplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
  StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

section Generic

variable {M : Type u} [AddCommMonoid M] {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (L : SSet.{u} ⥤ SSet.{u})

/-- **Components of `A_L` from connectedness of `L` on the nonzero-rank fibres only.** -/
theorem isPiZeroBij_locRank_of_fib (hL : ∀ X (v : Vec M X), v ≠ zv X → (L.obj (fib r X v)).IsConnected) :
    IsPiZeroBij (locRank r L) := by
  intro X
  refine (bijective_iff_fib_connected (locRank r L) X).2 fun v => ?_
  by_cases hv : v = zv X
  · subst hv
    exact fib_locRank_zero r L X
  · have := hL X v hv
    exact isConnected_of_iso (fibIso r L X v hv)

/-- **`locHom φ` is levelwise weak when `L` is weak on the nonzero-rank fibre maps.** -/
theorem locHom_weak_of_fib {B : GammaSpace.{u}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M} (φ : A ⟶ B)
    (hφ : φ ≫ rB = rA) (hf : ∀ X (v : Vec M X), v ≠ zv X → SSetW.IsWeakEquivalence (L.map (fibHom φ hφ X v)))
    (X : FinPt) : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((locHom L φ hφ).hom.app X)) := by
  refine TwoSidedGrothendieckInvariance.FixedObj.weak_of_conj (locSigmaIso rA L X) (locSigmaIso rB L X) (locHom_sigma L φ hφ X)
    (TwoSidedGrothendieckInvariance.FixedObj.weak_sigmaMapSS _ fun o => ?_)
  rcases o with _ | v
  · exact SSetW.isWeakEquivalence_of_isIso (𝟙 ptSS)
  · exact hf X v.1 v.2

end Generic

open StableAdams.ArithmeticFractureSquare.ModP

variable (p : ℕ) [Fact p.Prime]

/-- The domain of the supplied `𝒫_p` theorems: a vertex, simply connected realization, finitely generated homology. -/
def HasGoodFib (K : SSet.{0}) : Prop :=
  Nonempty (K _⦋0⦌) ∧ SimplyConnectedSpace (SSet.toTop.obj K) ∧
    ∀ n : ℕ, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{0} ℤ) (TopCat.of (SSet.toTop.obj K)) n)

/-- **`𝒫_p K` is connected for good `K`.** -/
theorem isConnected_pU (K : SSet.{0}) (hK : HasGoodFib K) : ((pUFunctor p).obj K).IsConnected := by
  obtain ⟨⟨x⟩, hsc, hH⟩ := hK
  have h := (pU_endpoint_general p K x hH).2.1
  refine (SSet.isConnected_iff _).2 ⟨?_, ⟨(varthetaNat p).app K |>.app _ x⟩⟩
  have : Subsingleton (ZerothHomotopy (PUp p K)) := (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  exact (StableAdams.GammaSpaceHomotopyTheory.singularPiZeroEquiv (PUp p K)).injective.subsingleton

/-- **The rank-zero hypothesis of `isSpecial_KLoc` holds for `𝒫_p` unconditionally.** -/
theorem hZ_KGeom_pU :
    SSetW.IsWeakEquivalence (toZ (pUFunctor p) rankHom ((pUFunctor p).obj (fib rankHom (FinPt.of 1) (zv _)))
      (zv (FinPt.of 1)) rfl) := by
  refine (weak_iff_contractible _ (fun K => (fib_locRank_zero_unique rankHom (L := pUFunctor p) (FinPt.of 1) K).1)
    (fun K => (fib_locRank_zero_unique rankHom (L := pUFunctor p) (FinPt.of 1) K).2)).2 ?_
  exact weq_toPt_pU p _ ⟨_, rk_point rankHom (FinPt.of 1) _⟩ (contractible_fib_rankHom_zero (FinPt.of 1))

section PiZero

variable (hG : ∀ X (v : Vec ℕ X), v ≠ zv X → HasGoodFib (fib rankHom X v))

include hG

theorem isPiZeroBij_kLocRank_pU : IsPiZeroBij (kLocRank (pUFunctor p)) :=
  isPiZeroBij_locRank_of_fib rankHom (pUFunctor p) fun X v hv => isConnected_pU p _ (hG X v hv)

theorem isIso_stableHomotopyGroupMap_kuLocToHZ_pU : IsIso (Spectrum.stableHomotopyGroupMap (kuLocToHZ (pUFunctor p)) 0) := by
  refine isIso_stableHomotopyGroupMap_nabla_zero_of_redHomology _ fun k => ?_
  rw [show GammaSpace.nablaLevelMap (kLocRank (pUFunctor p) ≫ natToInt) (k + 2) =
      GammaSpace.nablaLevelMap (kLocRank (pUFunctor p)) (k + 2) ≫ GammaSpace.nablaLevelMap natToInt (k + 2) from rfl,
    redChainsMap_comp, homologyMap_comp]
  have := isIso_redHomology_of_isPiZeroBij (ModuleCat.of ℤ ℤ) (k + 2) _ (isPiZeroBij_kLocRank_pU p hG)
  have := isIso_redHomology_natToInt (ModuleCat.of ℤ ℤ) (k + 1)
  infer_instance

end PiZero

/-- **The localized unitary comparison for `𝒫_p` is levelwise weak** on good nonzero-rank fibres. -/
theorem klToBl_weak_pU (hG : ∀ X (v : Vec ℕ X), v ≠ zv X → HasGoodFib (fib rankHom X v))
    (hG' : ∀ X (v : Vec ℕ X), v ≠ zv X → HasGoodFib (fib dimHom X v)) (X : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((klToBl (pUFunctor p)).hom.app X)) := by
  refine locHom_weak_of_fib (pUFunctor p) inclΓ incl_rank (fun X v hv => ?_) X
  obtain ⟨⟨x⟩, hsc, hH⟩ := hG X v hv
  obtain ⟨-, hsc', hH'⟩ := hG' X v hv
  exact weq_pU_map_general p _ (fibHom_inclΓ_weak X v) x hH hH'

end StableAdams.AlgebraicPermutativeCategories.RankLocal
