module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.Functoriality
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.ConstantPathInclusion.FixedPointScalar
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A fibre scalar at a fixed vertex in continuation coordinates

At a strictly fixed vertex, the anchored homology map is induced by the
literal fixed-vertex fibre map. Over a simply connected base, the same
scalar then acts at every anchor.
-/

open CategoryTheory Simplicial HomotopicalAlgebra StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

noncomputable section

universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (R : Type u) [CommRing R] (k : ℕ)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  (p : C(E, B))

private def fibreEndpointCast {b d : B} (h : b = d) :
    C(fiber (endpointMap p) b, fiber (endpointMap p) d) :=
  ⟨fiberCongr (endpointMap p) h, (fiberCongr (endpointMap p) h).continuous⟩

private theorem fibreEndpointCast_val {b d : B} (h : b = d) (z : fiber (endpointMap p) b) :
    (fibreEndpointCast p h z).1 = z.1 := by
  subst d
  rfl

variable [SimplyConnectedSpace B]

private theorem homotopyFibreContinuation_eq_fiberCongr {b d : B} (h : b = d) :
    (homotopyFibreContinuation R k p b d).hom =
      nH R k (TopCat.toSSet.map (TopCat.ofHom
        (fibreEndpointCast p h))) := by
  subst d
  let : Fibration (TopCat.toSSet.map (TopCat.ofHom (endpointMap p))) :=
    isKanFibration_toSSet_map _ (isSerreFibration_endpointMap p)
  rw [homotopyFibreContinuation, orientationContinuation_self, Iso.refl_hom]
  change 𝟙 _ = nH R k (TopCat.toSSet.map (𝟙 _))
  rw [TopCat.toSSet.map_id, nH_id]

variable {p} (a : C(E, E)) (c : C(B, B)) (sq : p.comp a = c.comp p)

/-- At a fixed vertex, the literal endpoint correction agrees with
continuation on homology. -/
theorem anchoredHomotopyFibreMap_eq_fixed {b : B} (hb : c b = b) :
    anchoredHomotopyFibreMap R k a c sq b b =
      nH R k (TopCat.toSSet.map (TopCat.ofHom (fixedHomotopyFibreMap a c sq hb))) := by
  have hm : (fibreEndpointCast p hb).comp
      (homotopyFibreSquareMap a c sq b) = fixedHomotopyFibreMap a c sq hb := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    change (fibreEndpointCast p hb (homotopyFibreSquareMap a c sq b z)).1 =
      (fixedHomotopyFibreMap a c sq hb z).1
    rw [fibreEndpointCast_val]
    rfl
  rw [anchoredHomotopyFibreMap, homotopyFibreContinuation_eq_fiberCongr R k p hb,
    ← nH_comp, ← Functor.map_comp, ← TopCat.ofHom_comp, hm]

/-- Scalar multiplication at one anchor determines the endomorphism at
every anchor of the same simply connected base. -/
theorem anchoredHomotopyFibreMap_end_scalar (s : ℕ) (b d : B)
    (hs : anchoredHomotopyFibreMap R k a c sq b b = s • 𝟙 _) :
    anchoredHomotopyFibreMap R k a c sq d d = s • 𝟙 _ := by
  let C (x y : B) := (homotopyFibreContinuation R k p x y).hom
  have hC (x y z : B) : C x y ≫ C y z = C x z :=
    congrArg Iso.hom (homotopyFibreContinuation_comp R k (f := p) x y z)
  have hn := homotopyFibreSquareMap_continuation R k a c sq b d
  change nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq b))) ≫
    C (c b) (c d) =
    C b d ≫ nH R k (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreSquareMap a c sq d))) at hn
  have h :
      anchoredHomotopyFibreMap R k a c sq b b ≫ C b d =
        C b d ≫ anchoredHomotopyFibreMap R k a c sq d d := by
    unfold anchoredHomotopyFibreMap
    change (_ ≫ C (c b) b) ≫ C b d = C b d ≫ (_ ≫ C (c d) d)
    rw [Category.assoc, hC (c b) b d, ← hC (c b) (c d) d,
      ← Category.assoc, hn, Category.assoc]
  let : IsIso (C b d) := Iso.isIso_hom (homotopyFibreContinuation R k p b d)
  apply (cancel_epi (C b d)).mp
  rw [← h, hs, Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id]

end StableAdams.RankOneFiberDegree
