module

public import Mathlib.Topology.Homotopy.HomotopyGroup
public import StableAdams.Topology.Grassmannian.DirectSum.SingularCommutativity
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.KTheory.BU.SecondHomology
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

private def counitPiEquiv (X : TopCat.{0}) (k : ℕ)
    (x : SSet.toTop.obj (TopCat.toSSet.obj X)) :=
  MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
    (sSetTopAdj.counit.app X).hom (rfl : (sSetTopAdj.counit.app X).hom x = _))
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit X).2.2 (k + 2) x)

private theorem int_torsionFree {A : Type*} [CommGroup A] (e : A ≃* Multiplicative ℤ)
    (s : ℤ) (hs : s ≠ 0) (v : Additive A) (hv : s • v = 0) : v = 0 := by
  let f : Additive A ≃+ ℤ := e.toAdditive
  apply f.injective
  have h := congrArg f hv
  rw [map_zsmul, map_zero, zsmul_eq_mul] at h
  simpa using (mul_eq_zero.mp h).resolve_left hs

/-- Integral degree-two torsion detection on the actual realized finite
Grassmannian stage, at every point, including rank one. -/
theorem placGrassmannianStage_piTwo_torsionFree (m : ℕ) (hm : 1 ≤ m)
    (x : SSet.toTop.obj (SG m)) (s : ℤ) (hs : s ≠ 0)
    (v : Additive (HomotopyGroup (Fin 2) (SSet.toTop.obj (SG m)) x)) (hv : s • v = 0) : v = 0 := by
  let e := counitPiEquiv (TopCat.of (Ginf m)) 0 x
  obtain ⟨i⟩ := nonempty_pi2_Ginf_mulEquiv_int hm ((sSetTopAdj.counit.app (TopCat.of (Ginf m))).hom x)
  exact int_torsionFree (e.trans i) s hs v hv

end StableAdams.PLocalStableAdamsConjecture
