module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiberSequence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def rationalSourceTerminalPoint : rationalSourceRealization.obj (Δ[0] : SSet.{u}) :=
  vertex (TopCat.toSSetObj₀Equiv.symm
    (vertex ((ratCompletionUnit (Δ[0] : SSet.{u})).app _ (SSet.stdSimplex.obj₀Equiv.symm 0))))

theorem rationalSourceTerminal_subsingleton :
    Subsingleton (rationalSourceRealization.obj (Δ[0] : SSet.{u})) := by
  let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let qv := (ratCompletionUnit (Δ[0] : SSet.{u})).app _ v0
  let _ : Subsingleton (SSet.toTop.obj (ratCompletionFunctor.obj (Δ[0] : SSet.{u}))) :=
    real_sub _ (ratCompletion_sub _ lsub_pt) qv
  exact real_sub _ (sing_sub _) (TopCat.toSSetObj₀Equiv.symm (vertex qv))

def rationalSourcePoint (K : SSet.{u}) (x : K _⦋0⦌) : rationalSourceRealization.obj K :=
  rationalSourceRealization.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) rationalSourceTerminalPoint

theorem rationalSourcePoint_natural {K L : SSet.{u}} (f : K ⟶ L) (x : K _⦋0⦌) :
    rationalSourceRealization.map f (rationalSourcePoint K x) =
      rationalSourcePoint L (f.app _ x) := by
  change (rationalSourceRealization.map (SSet.const x) ≫ rationalSourceRealization.map f)
    rationalSourceTerminalPoint = _
  rw [← Functor.map_comp, SSet.const_comp]
  rfl

theorem rationalSource_zero_of_const {KF KE KB : SSet.{u}} (j : KF ⟶ KE) (p : KE ⟶ KB)
    (b : KB _⦋0⦌) (hz : j ≫ p = SSet.const b) :
    ∀ z, rationalSourceRealization.map p (rationalSourceRealization.map j z) = rationalSourcePoint KB b := by
  let _ := rationalSourceTerminal_subsingleton.{u}
  intro z
  change (rationalSourceRealization.map j ≫ rationalSourceRealization.map p) z = _
  rw [← Functor.map_comp, hz, const_factor, Functor.map_comp]
  change rationalSourceRealization.map (SSet.const b : (Δ[0] : SSet.{u}) ⟶ KB) _ = _
  exact congrArg (rationalSourceRealization.map (SSet.const b : (Δ[0] : SSet.{u}) ⟶ KB))
    (Subsingleton.elim _ rationalSourceTerminalPoint)

end StableAdams.RankOneFiberDegree
