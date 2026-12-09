module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.TotalSpaceAcyclic
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.AcyclicFiberOfHomologyIso
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalenceFiber
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Coefficients
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SimplyConnectedRComparison StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration SSet.modelCategoryQuillen

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
set_option maxHeartbeats 1200000
noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

private theorem zero_coeff_of_finite {K : Type u} [Field K] (X : SSet.{u}) (a : ℕ)
    (h : IsZero (X.homology (ModuleCat.of K K) a)) (M : ModuleCat.{u} K) [Module.Finite K M] :
    IsZero (X.homology M a) := by
  let F := coeffFunctor (R := K) X ⋙ HomologicalComplex.homologyFunctor _ _ a
  have hf (r : ℕ) : IsZero (F.obj (ModuleCat.of K (Fin r → K))) := by
    induction r with
    | zero => exact F.map_isZero (ModuleCat.isZero_of_subsingleton _)
    | succ r ih =>
      have he := (coeffFunctor_shortExact X (consSES_shortExact (R := K) r)).homology_exact₂ a
      suffices hsub : Subsingleton (F.obj (ModuleCat.of K (Fin (r+1) → K))) from
        @ModuleCat.isZero_of_subsingleton _ _ _ hsub
      refine ⟨fun x y => ?_⟩
      obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).1 he x ((ModuleCat.subsingleton_of_isZero ih).elim _ _)
      obtain ⟨w,hw⟩ := (ShortComplex.moduleCat_exact_iff _).1 he y ((ModuleCat.subsingleton_of_isZero ih).elim _ _)
      exact hv.symm.trans ((congrArg _ ((ModuleCat.subsingleton_of_isZero h).elim v w)).trans hw)
  change IsZero (F.obj M)
  let e : M ≅ ModuleCat.of K (Fin (Module.finrank K M) → K) := (Module.finBasis K M).equivFun.toModuleIso
  exact (hf (Module.finrank K M)).of_iso (F.mapIso e)

section ConstantCoefficients
variable (K : Type u) [CommRing K] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b : B)

/-- The second page vanishes in odd total degrees when the base with fibre
coefficients and the fibre itself have the corresponding odd-degree vanishings. -/
theorem evenSerre_secondPage_odd
    (hB : ∀ a, Odd a → ∀ j, IsZero ((TopCat.toSSet.obj B).homology
      (NH K j (TopCat.toSSet.obj (fiberTop p b))) a))
    (hF : ∀ j, Odd j → IsZero (mathlibH K (fiberTop p b) j))
    (a j : ℕ) (hn : Odd (a+j)) : ∀ v : serrePage K p 1 a j, v = 0 := by
  let M := NH K j (TopCat.toSSet.obj (fiberTop p b))
  let Y := TopCat.toSSet.obj B
  let e := serreSecondPageConstant K j p b a (monodromy_hom_eq_id K p j)
  have hzero : IsZero (Y.homology M a) := by
    by_cases he : Odd a
    · exact hB a he j
    · have hj : Odd j := by rw [Nat.odd_iff] at *; omega
      exact (HomologicalComplex.homologyFunctor _ _ a).map_isZero
        ((coeffFunctor Y).map_isZero ((hF j hj).of_iso (abutmentIso K (fiberTop p b) j)))
  have hz := hzero.of_iso ((Y.homotopyEquivNormalizedChainComplex M).toHomologyIso a).symm
  let _ := ModuleCat.subsingleton_of_isZero hz
  exact fun v => e.injective (Subsingleton.elim _ _)

/-- Odd-degree vanishing for arbitrary constant coefficients on the base suffices for
odd-degree vanishing on the total space, with no finiteness hypothesis on the fibre. -/
theorem evenSerre_oddHomology_of_constantCoefficients
    (hB : ∀ a, Odd a → ∀ j, IsZero ((TopCat.toSSet.obj B).homology
      (NH K j (TopCat.toSSet.obj (fiberTop p b))) a))
    (hF : ∀ j, Odd j → IsZero (mathlibH K (fiberTop p b) j))
    (n : ℕ) (hn : Odd n) : IsZero (mathlibH K X n) := by
  apply isZero_total_of_secondPage_diagonal K p n
  intro a ha
  let j := n-a
  have hsum : n = a+j := by dsimp [j]; omega
  apply E_zero_congr rfl hsum.symm
  exact evenSerre_secondPage_odd K p b hB hF a j (hsum ▸ hn)

end ConstantCoefficients

variable (K : Type u) [Field K] {X B : TopCat.{u}} (p : X ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B] (b : B)

/-- An even base and even fibre give an even total space over a field when each fibre homology is finite dimensional. -/
theorem evenSerre_oddHomology_vanish (hB : ∀ a, Odd a → IsZero (mathlibH K B a))
    (hF : ∀ j, Odd j → IsZero (mathlibH K (fiberTop p b) j))
    (hfin : ∀ j, Module.Finite K (mathlibH K (fiberTop p b) j))
    (n : ℕ) (hn : Odd n) : IsZero (mathlibH K X n) := by
  apply evenSerre_oddHomology_of_constantCoefficients K p b _ hF n hn
  intro a ha j
  let _ := hfin j
  let _ := Module.Finite.equiv (abutmentIso K (fiberTop p b) j).symm.toLinearEquiv
  exact zero_coeff_of_finite _ a (hB a ha) _

/-- When the base has zero homology one degree above the first possible positive fibre class, that class survives. -/
theorem evenSerre_fibreEdge_injective [PathConnectedSpace (fiberTop p b)] (d : ℕ) (hd : 1 ≤ d)
    (hB : IsZero (mathlibH K B (d+1)))
    (hF : ∀ j : ℕ, 1 ≤ j → j < d → IsZero (mathlibH K (fiberTop p b) j)) :
    Function.Injective (SSet.homologyMap (TopCat.toSSet.map (fiberTopι p b)) (ModuleCat.of K K) d).hom := by
  let _ := ModuleCat.subsingleton_of_isZero hB
  have hs : Function.Surjective (SSet.homologyMap (TopCat.toSSet.map p) (ModuleCat.of K K) (d+1)).hom :=
    fun z => ⟨0, Subsingleton.elim _ _⟩
  have hi := injective_hcMap_fibreInclChains_of_perm K p b d hd (monodromy_hom_eq_id K p d)
    (permPart_eq_top_of_surjective K p b (d+1) hs) hF
  let e := abutmentEquiv K (fiberTop p b) d
  intro x y hxy
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  rw [← abutmentEquiv_natural K, ← abutmentEquiv_natural K] at hxy
  exact congrArg e (hi ((abutmentEquiv K X d).injective hxy))

end StableAdams.RankOneFiberDegree
