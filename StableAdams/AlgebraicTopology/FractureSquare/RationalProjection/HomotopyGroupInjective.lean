module

public import StableAdams.AlgebraicTopology.FractureSquare.RationalProjection.Basic
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u
namespace StableAdams.RankOneFiberDegree

/-- In degrees at least two, the rational leg of the arithmetic pullback
detects classes whenever the integral input group is torsion-free. -/
theorem pURationalSourceProjection_pi_injective (p : ℕ) [Fact p.Prime]
    (K : SSet.{u}) [SSet.KanComplex K] (x : K _⦋0⦌)
    (h0 : Subsingleton K.π₀) (h1 : ∀ y, Subsingleton (KanCx.π K 1 y))
    (hfg : ∀ i, FGπ K x i) (k : ℕ)
    (htf : ∀ s : ℤ, s ≠ 0 → ∀ v : Additive (HomotopyGroup (Fin (k + 2))
      (SSet.toTop.obj K) (realPt K x)), s • v = 0 → v = 0) :
    Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2))
      (pURationalSourceProjection p K) (x := (thetaPU p K).hom (realPt K x)) rfl) := by
  let := kanComplex_ratCompletion K x
  let : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  let rational := MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k+2))
    (aU K) (x := realPt K x) rfl)
  let unit := MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k+2))
    (thetaPU p K).hom (x := realPt K x) rfl)
  let proj := MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k+2))
    (pURationalSourceProjection p K) (x := (thetaPU p K).hom (realPt K x)) rfl)
  obtain ⟨e, he⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x k (ratPi K x h0 h1 k)
  have hrat : Function.Injective rational := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    obtain ⟨s, hs, h⟩ := (torsion_of_tensorEquiv (nonZeroDivisors ℤ) ℚ rational e he).1 v hv
    exact htf s (nonZeroDivisors.ne_zero hs) v h
  obtain ⟨ep, hep⟩ := pU_pi p K x h0 h1 hfg k
  have hu := sLoc_of_tensorEquiv p unit ep hep
  have comp (v) : proj (unit v) = rational v :=
    congrArg Additive.ofMul (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ rfl _ rfl (Additive.toMul v))
  have hinj : Function.Injective proj := by
    apply (injective_iff_map_eq_zero _).2
    intro z hz
    obtain ⟨s, hs, v, hv⟩ := hu.2 z
    have h : rational v = 0 := by
      rw [← comp, ← hv, map_zsmul, hz, smul_zero]
      rfl
    have hv0 := hrat (h.trans rational.map_zero.symm)
    apply (isLocal_PUp p K x h0 h1 hfg k s hs).injective
    simp only [hv, hv0, map_zero, smul_zero]
  exact fun _ _ h => Additive.ofMul.injective (hinj (congrArg Additive.ofMul h))

end StableAdams.RankOneFiberDegree
