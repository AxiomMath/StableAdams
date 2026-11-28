module

public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
public import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.TotalSpaceAcyclic
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.AlgebraicTopology.EilenbergMacLane.RationalHomology.OddDegree
import StableAdams.AlgebraicTopology.Postnikov.EvenHomotopy.SerreSpectralSequence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration StableAdams.OddSphereHomotopyType.Rational StableAdams.OddSphereHomotopyType.Rational.EM
open SSet.modelCategoryQuillen
open scoped Topology.Homotopy

noncomputable section
namespace StableAdams.RankOneFiberDegree

variable {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] {z : Z}
  (hZ : HasPointedCWType Z z) (hab : ∀ a b : HomotopyGroup.Pi 1 Z z, a*b = b*a)

theorem postnikovEvenFib_isKZ (k : ℕ)
    (e : Nonempty (HomotopyGroup.Pi (2*k+2) Z z ≃* Multiplicative ℤ)) :
    IsKZ (2*k+2) (Fib hZ hab (2*k)) := by
  let _ := pathConnectedSpace_Fib hZ hab (2*k)
  refine IsKZ.of_mulEquiv (fun i _ hi x => ?_) (fibBase hZ hab (2*k)) ((fibEquiv hZ hab (2*k)).trans e.some)
  rcases lt_or_gt_of_ne hi with h | h
  · exact subsingleton_homotopyGroup_Fib_lt hZ hab (2*k) x i h
  · exact subsingleton_homotopyGroup_Fib_gt hZ hab (2*k) x i h

private theorem zeroH_of_trivial_pi (X : TopCat.{0}) [PathConnectedSpace X]
    (h : ∀ x : X, ∀ i : ℕ, Subsingleton (HomotopyGroup.Pi (i+1) X x)) (n : ℕ) (hn : 0 < n) :
    IsZero (mathlibH ℚ X n) := by
  let hs := subsingleton_singH_of_connected ℚ X (n+1) (fun x i _ => h x i) (Nat.ne_of_gt hn) (by omega : n < n+1)
  exact ModuleCat.isZero_iff_subsingleton.mpr ((abutmentEquiv ℚ X n).toEquiv.subsingleton_congr.mp hs)

private theorem oddFib_allPositiveHomology_vanish (k : ℕ) (ht : Subsingleton (HomotopyGroup.Pi (k+2) Z z))
    (n : ℕ) (hn : 0 < n) : IsZero (mathlibH ℚ (TopCat.of (Fib hZ hab k)) n) := by
  let _ := pathConnectedSpace_Fib hZ hab k
  apply zeroH_of_trivial_pi _ _ n hn
  intro x i
  rcases lt_trichotomy (i+1) (k+2) with h | he | h
  · exact subsingleton_homotopyGroup_Fib_lt hZ hab k x _ h
  · rw [he]
    exact subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (fibBase hZ hab k) x) _
      ((fibEquiv hZ hab k).toEquiv.subsingleton_congr.mpr ht)
  · exact subsingleton_homotopyGroup_Fib_gt hZ hab k x _ h

theorem postnikovStage_piOne_of_sc (m : ℕ) (hm : 1 ≤ m) (x : P hZ hab m) : Subsingleton (HomotopyGroup.Pi 1 (P hZ hab m) x) := by
  let _ := pathConnectedSpace_P hZ hab m
  exact subsingleton_homotopyGroup_of_joined (PathConnectedSpace.joined (base hZ hab m) x) _
    ((unitEquiv hZ hab m 1 hm).subsingleton_congr.mp (SphereDegreeGen.subsingleton_pi1_of_simplyConnected z))

theorem postnikovStage_oddHomology_vanish_of_EM
    (hEM : ∀ j, 1 ≤ j → EvenEMBound (2*j))
    (hEven : ∀ k, Nonempty (HomotopyGroup.Pi (2*k+2) Z z ≃* Multiplicative ℤ))
    (hOdd : ∀ k, Subsingleton (HomotopyGroup.Pi (2*k+3) Z z)) (m : ℕ) (hm : 1 ≤ m) :
    ∀ n, Odd n → IsZero (mathlibH ℚ (P hZ hab m) n) := by
  induction m, hm using Nat.le_induction with
  | base =>
    intro n hn
    let _ := pathConnectedSpace_P hZ hab 1
    apply zeroH_of_trivial_pi _ _ n (by obtain ⟨r,hr⟩ := hn; omega)
    intro x i
    cases i with
    | zero => exact postnikovStage_piOne_of_sc hZ hab 1 le_rfl x
    | succ i => exact subsingleton_homotopyGroup_P hZ hab 1 x _ (by omega)
  | succ m hm ih =>
    obtain ⟨k,rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    let p := TopCat.ofHom (proj hZ hab (k+1))
    let b := base hZ hab (k+1)
    let _ := pathConnectedSpace_P hZ hab (k+1)
    let _ : SimplyConnectedSpace (P hZ hab (k+1)) :=
      SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 (postnikovStage_piOne_of_sc hZ hab _ hm)
    let _ : Fibration (TopCat.toSSet.map p) := isKanFibration_toSSet_map p (isSerreFibration_proj hZ hab k)
    let _ : PathConnectedSpace (fiberTop p b) := pathConnectedSpace_Fib hZ hab k
    intro n hn
    rcases Nat.even_or_odd k with ⟨j,hj⟩ | ⟨j,hj⟩
    · have he : k = 2*j := by omega
      clear hj
      subst k
      have h := hEM (j+1) (by omega) (Fib hZ hab (2*j))
        (by simpa only [Nat.mul_add, Nat.mul_one] using postnikovEvenFib_isKZ hZ hab j (hEven j))
      apply evenSerre_oddHomology_vanish ℚ p b ih _ (fun t => (h t).1) n hn
      intro t ht
      have hnd : ¬ 2*(j+1) ∣ t := fun ⟨i,hi⟩ => by obtain ⟨r,hr⟩ := ht; rw [hi, mul_assoc] at hr; omega
      change IsZero (HQ (Fib hZ hab (2*j)) t)
      let _ := (h t).1
      exact ModuleCat.isZero_iff_subsingleton.mpr ((Module.finrank_zero_iff (R := ℚ)).mp
        (Nat.eq_zero_of_le_zero (by simpa [hnd] using (h t).2)))
    · have he : k = 2*j+1 := by omega
      clear hj
      subst k
      apply isZero_total_of_page ℚ p b n (ih n hn)
      exact fun t ht _ => oddFib_allPositiveHomology_vanish hZ hab (2*j+1) (hOdd j) t ht

/-- Every finite Postnikov stage has vanishing odd rational homology under the alternating cyclic/zero hypothesis. -/
theorem postnikovStage_oddHomology_vanish
    (hEven : ∀ k, Nonempty (HomotopyGroup.Pi (2*k+2) Z z ≃* Multiplicative ℤ))
    (hOdd : ∀ k, Subsingleton (HomotopyGroup.Pi (2*k+3) Z z)) (m : ℕ) (hm : 1 ≤ m)
    (n : ℕ) (hn : Odd n) : IsZero (mathlibH ℚ (P hZ hab m) n) :=
  postnikovStage_oddHomology_vanish_of_EM hZ hab evenEMBound_all hEven hOdd m hm n hn

end StableAdams.RankOneFiberDegree
