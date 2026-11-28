module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.LongExactSequence
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.Kernel
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.CrossTermGeneration
import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The loop shift of Moore homology

For a simplicial module `N` over a commutative ring:

* `subsingleton_moore_V_of_chains`: `H_k(N (V X)) = 0` when `H_k(X; R) = 0` (`V X` is a retract of
  the free chains);
* `subsingleton_moore_of_chains`: `H_k(N G) = 0` when `H_k(U G; R) = 0` (`ε : V (U G) ⟶ G` is onto
  on Moore homology);
* `subsingleton_moore_P0`: the based path module `P0 N` has vanishing Moore homology in positive
  degrees (its underlying simplicial set is contractible, `subsingleton_NH_P0`);
* **`loopShift_bijective`**: if `H_0(N N) = 0`, the connecting map of the short exact sequence
  `0 → ΩN → P0 N → N → 0` is a bijection `H_{j+1}(N N) ≅ H_j(N (ΩN))` for every `j ≥ 1`.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open SSet StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
  StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.HomogeneousBarChains

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

variable {R : Type u} [CommRing R]

/-- `H_k(N (V X)) = 0` when `H_k(X; R) = 0`. -/
theorem subsingleton_moore_V_of_chains (X : SSet.{u}) (x₀ : X _⦋0⦌) (k : ℕ)
    (h : Subsingleton ((X.chainComplex (ModuleCat.of R R)).homology k)) :
    Subsingleton ((moore (V R X)).homology k) := by
  have hI := isIso_homologyMap_inclusionOfMoore (V R X) k
  have hc : HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) k ≫
      HomologicalComplex.homologyMap
        ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (rmap R X x₀)) k = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, imap_rmap,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  have hF : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (F R X)).homology k) :=
    (HomologicalComplex.homologyMapIso (freeChainIso R X) k).toLinearEquiv.toEquiv.subsingleton
  have hA : Subsingleton (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (V R X)).homology k) := by
    refine ⟨fun a b => ?_⟩
    have ha := congrArg (fun φ => φ.hom a) hc
    have hb := congrArg (fun φ => φ.hom b) hc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq] at ha hb
    rw [← ha, ← hb, Subsingleton.elim ((HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) k).hom a)]
  exact ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X)) k)).1).subsingleton

/-- `H_k(N G) = 0` when `H_k(U G; R) = 0`. -/
theorem subsingleton_moore_of_chains (G : SimplicialObject (ModuleCat.{u} R)) (k : ℕ)
    (h : Subsingleton (((UM G).chainComplex (ModuleCat.of R R)).homology k)) :
    Subsingleton ((moore G).homology k) := by
  have := subsingleton_moore_V_of_chains (UM G) (zeroV G) k h
  exact (eps_surjective G k).subsingleton

/-- Chains versus normalized chains of a simplicial set. -/
lemma subsingleton_chains_of_NH (X : SSet.{u}) (k : ℕ) (h : Subsingleton (NH R k X)) :
    Subsingleton ((X.chainComplex (ModuleCat.of R R)).homology k) := by
  have hq : IsIso (HomologicalComplex.homologyMap
      (X.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).hom k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((X.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).quasiIso_hom.quasiIsoAt k)
  exact ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap
    (X.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).hom k)).1).subsingleton

/-- **The based path module is Moore-acyclic in positive degrees.** -/
theorem subsingleton_moore_P0 (N : SimplicialObject (ModuleCat.{u} R)) (k : ℕ) (hk : 1 ≤ k) :
    Subsingleton ((moore (P0 N)).homology k) :=
  subsingleton_moore_of_chains (P0 N) k
    (subsingleton_chains_of_NH _ k (subsingleton_NH_P0 R N k hk))

/-- **The loop shift**: `δ : H_{j+1}(N N) ≅ H_j(N (ΩN))` for `j ≥ 1`, when `H_0(N N) = 0`. -/
theorem loopShift_bijective (N : SimplicialObject (ModuleCat.{u} R))
    (hN : Subsingleton ((moore N).homology 0)) (j : ℕ) (hj : 1 ≤ j) :
    Function.Bijective ((mooreSC_shortExact (pq_surjective N hN)).δ (j + 1) j rfl).hom :=
  δ_bijective_of_vanish (mooreSC_shortExact (pq_surjective N hN)) j
    (subsingleton_moore_P0 N (j + 1) (by omega)) (subsingleton_moore_P0 N j hj)

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
