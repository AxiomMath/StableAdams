module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.AcyclicFiber.HomotopyGroupBijective
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport

namespace StableAdams.McDuffSegalGroupCompletion.FibreAcyclic


/-- **Bijectivity on `π_n` transports along paths.** -/
theorem bijective_at_of_path {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x₀ x : X}
    (δ : Path x₀ x) (n : ℕ)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x₀ = f x₀))) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x)) := by
  have key : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x = f x) =
      basepointChange ((δ.map f.continuous).cast rfl rfl) n ∘
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f (rfl : f x₀ = f x₀) ∘ (basepointChange δ n).symm := by
    funext d
    simp only [Function.comp_apply]
    rw [basepointChange_map' f rfl rfl δ n, Equiv.apply_symm_apply]
  rw [key]
  exact (basepointChange _ n).bijective.comp (h.comp (basepointChange δ n).symm.bijective)

lemma hgMap_eq_sffc {N : Type} {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) {x : X} {y : Y}
    (hg : g x = y) : StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.hgMap (N := N) g hg = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

private theorem sffc_map_eq {N : Type} {X Y : Type 1}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (x : X) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) (x := x) f rfl = StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap N f x :=
  funext fun a => Quotient.inductionOn a fun _ => rfl

/-- **A map of simplicial sets with acyclic homotopy fibres and bijective `π₁` is a weak equivalence.** -/
theorem weak_of_fibre_acyclic {K L : SSet.{1}} (g : K ⟶ L) [PathConnectedSpace (SSet.toTop.obj K)]
    [PathConnectedSpace (SSet.toTop.obj L)] (k₀ : SSet.toTop.obj K) {y₀ : SSet.toTop.obj L}
    (hy : (SSet.toTop.map g).hom k₀ = y₀)
    (h1 : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) (SSet.toTop.map g).hom hy))
    (hF : ∀ x : SSet.toTop.obj K, ∀ m, 0 < m →
      Subsingleton (singH (ULift.{1} ℤ) (fiberTop (endpointTop (SSet.toTop.map g).hom) ((SSet.toTop.map g).hom x)) m)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence g := by
  subst hy
  set F := (SSet.toTop.map g).hom
  have h1all : ∀ x, Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 1) F (rfl : F x = F x)) := fun x =>
    bijective_at_of_path F (PathConnectedSpace.somePath k₀ x) 1 h1
  have hSK := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace (SSet.toTop.obj K))).2
  have hSL := (pathConnectedSpace_iff_zerothHomotopy.1 (inferInstance : PathConnectedSpace (SSet.toTop.obj L))).2
  refine ⟨⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨.mk k₀, Subsingleton.elim _ _⟩⟩, fun n x => ?_⟩
  rw [← sffc_map_eq]
  exact bijective_homotopyGroupMap_of_fibre_acyclic F h1all hF (n + 1) x

end StableAdams.McDuffSegalGroupCompletion.FibreAcyclic
