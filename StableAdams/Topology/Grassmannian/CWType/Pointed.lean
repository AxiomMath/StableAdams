module

public import StableAdams.Topology.Grassmannian.CWType.SequentialUnion
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.Topology.Grassmannian.CWType.StabilizationNDR
import StableAdams.Topology.CWComplex.HomotopyType.WhiskerVertexModel
import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import StableAdams.Topology.CWComplex.HomotopyType.RefinementVertexModel
import StableAdams.Topology.Grassmannian.FrameBundle
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set Topology Matrix
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.SequentialMappingCone.GrassmannianTail StableAdams.SequentialMappingCone.GrassmannianPadding

universe u v w

namespace StableAdams.SequentialMappingCone.GrassmannianPointedCW

theorem hasPointedCWType_of_well_pointed {X : Type u} [TopologicalSpace X] (x : X)
    (hx : IsClosedHEP.{u} ({x} : Set X)) (hX : HasCWType X) : HasPointedCWType X x := by
  obtain ⟨Z, hZ, hT2, C, S, c, j, hj, ⟨e⟩⟩ := well_pointed_cw_zero_vertex_model hx hX
  let := hZ
  let := hT2
  let := S
  exact ⟨C, inferInstance, inferInstance, StableAdams.ArithmeticFractureSquare.CWHEP.Whisker.subtypeCW C, c, ⟨e.symm⟩⟩

theorem isClosedHEP_image_point {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [T1Space B]
    (f : C(A, B)) (hf : HasHEP.{w} f) (a : A)
    (ha : IsClosedHEP.{w} ({a} : Set A)) : IsClosedHEP.{w} ({f a} : Set B) := by
  have hcomp := HasHEP.comp' ha.2 hf
  have hr : range (f.comp (incl ({a} : Set A))) = {f a} := by
    ext b
    constructor
    · rintro ⟨⟨a', ha'⟩, h⟩
      have he : a' = a := mem_singleton_iff.mp ha'
      subst a'
      exact mem_singleton_iff.mpr h.symm
    · intro hb
      exact ⟨⟨a, rfl⟩, (mem_singleton_iff.mp hb).symm⟩
  refine ⟨isClosed_singleton, ?_⟩
  rw [← hr]
  exact hasHEP_incl_range _ hcomp

theorem square_grass_eq_one (n : ℕ) (P : Grass n n) : P.1 = 1 := by
  obtain ⟨V, rfl⟩ := q_surjective P
  exact mul_eq_one_comm.mp V.2

instance square_grass_subsingleton (n : ℕ) : Subsingleton (Grass n n) where
  allEq P Q := Subtype.ext ((square_grass_eq_one n P).trans (square_grass_eq_one n Q).symm)

theorem square_grass_point_isClosedHEP (n : ℕ) (P : Grass n n) :
    IsClosedHEP.{w} ({P} : Set (Grass n n)) := by
  have he : ({P} : Set (Grass n n)) = univ :=
    eq_univ_of_forall fun Q => mem_singleton_iff.mpr (Subsingleton.elim Q P)
  refine ⟨isClosed_singleton, ?_⟩
  rw [he]
  exact hasHEP_homeomorph (Homeomorph.Set.univ (Grass n n))

theorem tail_base_isClosedHEP (n k : ℕ) (P : Grass n n) :
    IsClosedHEP.{w} ({emb (tailStep (grassStep n) n) (Nat.zero_le k) P} :
      Set (Grass n (n + k))) := by
  induction k with
  | zero => simpa only [emb_self] using square_grass_point_isClosedHEP n P
  | succ k ih =>
    have hh := isClosedHEP_image_point (tailStep (grassStep n) n k)
      (padding_hasHEP n (n + k)) (emb (tailStep (grassStep n) n) (Nat.zero_le k) P) ih
    simpa only [emb_succ _ (Nat.zero_le k) (Nat.zero_le (k + 1))] using hh

theorem grass_pointed_cw_type_of_unpointed_finite (n : ℕ) (P : Grass n n)
    (hCW : ∀ k, HasCWType (Grass n (n + k))) :
    HasPointedCWType (Ginf n) (stgG n n P) :=
  grass_pointed_cw_type_of_finite_cw n P fun k =>
    hasPointedCWType_of_well_pointed _ (tail_base_isClosedHEP n k P) (hCW k)

end StableAdams.SequentialMappingCone.GrassmannianPointedCW
