module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.HomotopyCartesian
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transferring acyclic homotopy fibres along weak equivalences of arrows

Universe `1`, lifted integral coefficients with fixed coefficient transport.

* **`tAcyclic_hofib_of_path`**: integral acyclicity of the homotopy fibre of `F` over `y` transports along any path
  in the base (path monodromy `SerreSingularTransport.monodromy` of the endpoint fibration);
* `hc_id_square`, **`hc_of_weak_horiz`**: a strict square whose horizontal maps are weak equivalences is homotopy
  cartesian;
* **`tAcyclic_hofib_back`**, **`tAcyclic_hofib_fwd`**: for a strict square `g ≫ b = a ≫ g'` with `a`, `b` weak, acyclic
  homotopy fibres of `|g'|` give acyclic homotopy fibres of `|g|`, and conversely when the base of `g'` is
  path-connected.
-/

noncomputable section

open CategoryTheory Limits Simplicial HomotopicalAlgebra StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport

namespace StableAdams.McDuffSegalGroupCompletion.Hofib

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.McDuffSegalGroupCompletion.FibreAcyclic

open SSet.modelCategoryQuillen in
/-- **Acyclicity of homotopy fibres transports along paths.** -/
theorem tAcyclic_hofib_of_path {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (F : C(X, Y))
    {x y : Y} (γ : Path x y) (h : TAcyclic (fiberTop (endpointTop F) x)) : TAcyclic (fiberTop (endpointTop F) y) := by
  have : Fibration (TopCat.toSSet.map (endpointTop F)) :=
    isKanFibration_toSSet_map (endpointTop F) (isSerreFibration_endpointMap F)
  intro m hm
  have := h m hm
  have e1 := (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcEquivHomology (singChains (ULift.{1} ℤ) (fiberTop (endpointTop F) x)) m).toEquiv
  have e2 := (StableAdams.ArithmeticFractureSquare.SimplicialModel.hcEquivHomology (singChains (ULift.{1} ℤ) (fiberTop (endpointTop F) y)) m).toEquiv
  have e3 := (monodromy (ULift.{1} ℤ) m (endpointTop F) γ).toLinearEquiv.toEquiv
  exact (e2.trans (e3.symm.trans e1.symm)).subsingleton

attribute [local instance] KanQuillen.modelCategory

/-- **The identity square on a map is homotopy cartesian.** -/
theorem hc_id_square {X Y : SSet.{1}} (g : X ⟶ Y) :
    IsHomotopyCartesian sSetFact (𝟙 Y) g g (𝟙 X) (by simp) := by
  have : Fibration (fibRepP sSetFact g) := PuncturedCellRetraction.fibration_fibRepP g
  have : WeakEquivalence (fibRepI sSetFact g) :=
    (KanQuillen.weakEquivalence_iff _).2 (PuncturedCellRetraction.isWeakEquivalence_fibRepI g)
  rw [PuncturedCellRetraction.isHomotopyCartesian_iff_of_factorization sSetFact (𝟙 Y) g g (𝟙 X) _ (fibRepI sSetFact g)
    (fibRepP sSetFact g) (fibRep_fac sSetFact g), KanQuillen.weakEquivalence_iff]
  have hs : SSetW.IsWeakEquivalence (pullback.snd (𝟙 Y) (fibRepP sSetFact g)) :=
    SSetW.isWeakEquivalence_of_isIso _
  refine SSetW.IsWeakEquivalence.of_comp_left hs ?_
  rw [pullback.lift_snd, Category.id_comp]
  exact PuncturedCellRetraction.isWeakEquivalence_fibRepI g

/-- **A square with weak horizontal maps is homotopy cartesian.** -/
theorem hc_of_weak_horiz {X Y X' Y' : SSet.{1}} (g : X ⟶ Y) (g' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (w : g ≫ b = a ≫ g') (ha : SSetW.IsWeakEquivalence a) (hb : SSetW.IsWeakEquivalence b) :
    IsHomotopyCartesian sSetFact b g' g a w :=
  (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence b g' g a w (𝟙 Y') g' g' (𝟙 X') (by simp)
    b (𝟙 X') (𝟙 Y') a (by simp) (by simp) w (by simp) hb (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_id _) ha).2 (hc_id_square g')

/-- **Acyclic homotopy fibres pull back along weak equivalences of arrows.** -/
theorem tAcyclic_hofib_back {X Y X' Y' : SSet.{1}} (g : X ⟶ Y) (g' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (w : g ≫ b = a ≫ g') (ha : SSetW.IsWeakEquivalence a) (hb : SSetW.IsWeakEquivalence b)
    (h' : ∀ x' : SSet.toTop.obj X', TAcyclic (fiberTop (endpointTop (rz g')) (rz g' x'))) (x : SSet.toTop.obj X) :
    TAcyclic (fiberTop (endpointTop (rz g)) (rz g x)) := by
  have hR := (isOrdHomotopyCartesian_iff _ _ _ _ _).1
    ((isHomotopyCartesian_iff_realized g g' a b w).1 (hc_of_weak_horiz g g' a b w ha hb)) (rz g x)
  have e : rz b (rz g x) = rz g' (rz a x) := by rw [rz_comp_apply, rz_comp_apply, w]
  have h2 : TAcyclic (TopCat.of (hofib (rz g') (rz b (rz g x)))) := by
    rw [e]; exact h' (rz a x)
  exact (tAcyclic_iff_of_weak (TopCat.ofHom _) hR).2 h2

/-- **Acyclic homotopy fibres push forward along weak equivalences of arrows** (path-connected target base). -/
theorem tAcyclic_hofib_fwd {X Y X' Y' : SSet.{1}} (g : X ⟶ Y) (g' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (w : g ≫ b = a ≫ g') (ha : SSetW.IsWeakEquivalence a) (hb : SSetW.IsWeakEquivalence b)
    [PathConnectedSpace (SSet.toTop.obj Y')]
    (h : ∀ x : SSet.toTop.obj X, TAcyclic (fiberTop (endpointTop (rz g)) (rz g x))) (x' : SSet.toTop.obj X') :
    TAcyclic (fiberTop (endpointTop (rz g')) (rz g' x')) := by
  obtain ⟨c, -⟩ := ha.1.2 (ZerothHomotopy.mk x')
  obtain ⟨x₀, -⟩ := Quotient.exists_rep c
  have hR := (isOrdHomotopyCartesian_iff _ _ _ _ _).1
    ((isHomotopyCartesian_iff_realized g g' a b w).1 (hc_of_weak_horiz g g' a b w ha hb)) (rz g x₀)
  have h2 := (tAcyclic_iff_of_weak (TopCat.ofHom _) hR).1 (h x₀)
  exact tAcyclic_hofib_of_path (rz g') (PathConnectedSpace.somePath (rz b (rz g x₀)) (rz g' x')) h2

end StableAdams.McDuffSegalGroupCompletion.Hofib
