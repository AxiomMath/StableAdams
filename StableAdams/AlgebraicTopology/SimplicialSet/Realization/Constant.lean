module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Points

@[expose] public section

open Topology CategoryTheory Simplicial Opposite
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Topology.Homotopy

noncomputable section
universe u

namespace StableAdams.EvenPicardSpectrum

abbrev constantSSet (A : Type u) : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A

def constantVertex (A : Type u) (a : A) : SSet.toTop.obj (constantSSet A) :=
  vertex (K := constantSSet A) a

theorem constant_simplex_vertex (A : Type u) {n : ℕ} (a : (constantSSet A) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) : simplex a t = constantVertex A a :=
  calc simplex a t = simplex (K := constantSSet A) (n := 0) a
        (stdSimplex.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom t) :=
          simplex_map (K := constantSSet A) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) a t
    _ = simplex (K := constantSSet A) (n := 0) a
        (stdSimplex.map (𝟙 ⦋0⦌ : ⦋0⦌ ⟶ ⦋0⦌).toOrderHom default) := by
          congr 1
          exact Subsingleton.elim _ _
    _ = constantVertex A a := (vertex_map (K := constantSSet A) (show (constantSSet A) _⦋0⦌ from a) (𝟙 _)).symm

theorem constantVertex_surjective (A : Type u) : Function.Surjective (constantVertex A) := fun z => by
  obtain ⟨n, a, t, rfl⟩ := exists_simplex z
  exact ⟨a, (constant_simplex_vertex A a t).symm⟩

def constantComponent (A : Type u) : (constantSSet A).π₀ → A :=
  SSet.π₀.lift id fun _ _ e => e.src_eq.symm.trans e.tgt_eq

def constantCoordinate (A : Type u) (z : SSet.toTop.obj (constantSSet A)) : A :=
  constantComponent A (toπ₀ (constantSSet A) z)

theorem constantCoordinate_vertex (A : Type u) (a : A) :
    constantCoordinate A (constantVertex A a) = a := by
  change constantComponent A (toπ₀ (constantSSet A) (vertex (K := constantSSet A) a)) = a
  rw [toπ₀_vertex]
  rfl

def constantRealizationHomeo (A : Type u) [TopologicalSpace A] [DiscreteTopology A] :
    SSet.toTop.obj (constantSSet A) ≃ₜ A where
  toFun := constantCoordinate A
  invFun := constantVertex A
  left_inv z := by
    obtain ⟨a, rfl⟩ := constantVertex_surjective A z
    rw [constantCoordinate_vertex]
  right_inv := constantCoordinate_vertex A
  continuous_toFun := by
    have h := (toπ₀ (constantSSet A)).hom.continuous
    have hc : Continuous[⊥, inferInstance] (constantComponent A) := continuous_bot
    exact @Continuous.comp _ _ _ _ ⊥ _ _ (constantComponent A) hc h
  continuous_invFun := continuous_of_discreteTopology

theorem constantRealization_discrete (A : Type u) :
    DiscreteTopology (SSet.toTop.obj (constantSSet A)) := by
  let : TopologicalSpace A := ⊥
  let : DiscreteTopology A := ⟨rfl⟩
  exact (constantRealizationHomeo A).isEmbedding.discreteTopology

theorem homotopyGroup_discrete {X : Type u} [TopologicalSpace X] [TotallyDisconnectedSpace X]
    (x : X) (k : ℕ) : Subsingleton (HomotopyGroup (Fin (k + 1)) X x) := by
  let loops : Subsingleton (GenLoop (Fin (k + 1)) X x) := ⟨fun f g => by
    apply GenLoop.ext
    intro t
    have hf := TotallyDisconnectedSpace.eq_of_continuous f f.1.continuous t (fun _ => 0)
    have hg := TotallyDisconnectedSpace.eq_of_continuous g g.1.continuous t (fun _ => 0)
    exact hf.trans ((f.2 _ ⟨0, Or.inl rfl⟩).trans
      ((g.2 _ ⟨0, Or.inl rfl⟩).symm.trans hg.symm))⟩
  refine ⟨fun a b => ?_⟩
  exact Quotient.inductionOn₂ a b (fun f g => congrArg (Quotient.mk _) (loops.elim f g))

end StableAdams.EvenPicardSpectrum
