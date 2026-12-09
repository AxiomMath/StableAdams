module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingCone.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.Tactic.Basify
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

universe u
noncomputable section

namespace StableAdams.FreeSequentialSpectra.TwoEdges

open StableAdams.SequentialMappingCone.SequentialCone

def permute (e : Equiv.Perm (Fin 2)) : endpointPair.{u} ⟶ endpointPair where
  app _ := TypeCat.ofHom fun i ↦ ⟨e i.down⟩
  naturality _ _ _ := rfl

instance (e : Equiv.Perm (Fin 2)) : Mono (permute.{u} e) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro a b h
  apply ULift.ext
  exact e.injective (congrArg ULift.down h)

def attachment (e : Equiv.Perm (Fin 2)) : endpointPair.{u} ⟶ interval :=
  permute e ≫ endpointPairIncl

abbrev shape (e : Equiv.Perm (Fin 2)) : SSet.{u} :=
  pushout endpointPairIncl (attachment e)

def first (e : Equiv.Perm (Fin 2)) : interval.{u} ⟶ shape e :=
  pushout.inl _ _

def second (e : Equiv.Perm (Fin 2)) : interval.{u} ⟶ shape e :=
  pushout.inr _ _

def vertex (e : Equiv.Perm (Fin 2)) (i : Fin 2) (k : SimplexCategoryᵒᵖ) :
    (shape.{u} e).obj k :=
  (first e).app k (endpoint i k)

theorem vertex_natural (e : Equiv.Perm (Fin 2)) (i : Fin 2)
    {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l) :
    (shape e).map θ (vertex.{u} e i k) = vertex e i l :=
  (NatTrans.naturality_apply (first e) θ (endpoint i k)).symm

theorem glued_endpoints (e : Equiv.Perm (Fin 2)) (i : Fin 2)
    (k : SimplexCategoryᵒᵖ) :
    vertex.{u} e i k = (second e).app k (endpoint (e i) k) := by
  have h : endpointPairIncl.{u} ≫ first e = attachment e ≫ second e :=
    pushout.condition
  exact congrArg (fun f : endpointPair.{u} ⟶ shape e ↦ f.app k ⟨i⟩) h

def pointed (e : Equiv.Perm (Fin 2)) : PtSSet.{u} where
  obj k := ⟨(shape e).obj k, vertex e 0 k⟩
  map θ := ⟨(shape e).map θ, vertex_natural e 0 θ⟩
  map_id k := Pointed.Hom.ext (funext fun x ↦ congrArg
    (fun f : (shape e).obj k ⟶ (shape e).obj k ↦ f x) ((shape e).map_id k))
  map_comp θ ψ := Pointed.Hom.ext (funext fun x ↦ congrArg
    (fun f : (shape e).obj _ ⟶ (shape e).obj _ ↦ f x) ((shape e).map_comp θ ψ))

def constantCircle : interval.{u} ⟶ PtSSet.toSSet.obj ptCircle where
  app k := TypeCat.ofHom fun _ ↦ (ptCircle.obj k).point
  naturality k l θ := by
    ext x
    exact ((ptCircle.map θ).map_point).symm

theorem boundary_quot (e : Equiv.Perm (Fin 2)) :
    endpointPairIncl.{u} ≫ CircleQuotient.quot =
      attachment e ≫ constantCircle := by
  ext k i
  change CircleQuotient.quot.app k (endpoint i.down k) = (ptCircle.obj k).point
  exact CircleQuotient.quot_eq_of_const _ (fun _ _ ↦ rfl)

def collapseFirstRaw (e : Equiv.Perm (Fin 2)) :
    shape.{u} e ⟶ PtSSet.toSSet.obj ptCircle :=
  pushout.desc CircleQuotient.quot constantCircle (boundary_quot e)

theorem first_collapseFirst (e : Equiv.Perm (Fin 2)) :
    first.{u} e ≫ collapseFirstRaw e = CircleQuotient.quot :=
  pushout.inl_desc _ _ _

theorem second_collapseFirst (e : Equiv.Perm (Fin 2)) :
    second.{u} e ≫ collapseFirstRaw e = constantCircle :=
  pushout.inr_desc _ _ _

def collapseFirst (e : Equiv.Perm (Fin 2)) : pointed.{u} e ⟶ ptCircle where
  app k := ⟨(collapseFirstRaw e).app k, by
    have h := congrArg (fun f : interval.{u} ⟶ PtSSet.toSSet.obj ptCircle ↦
      f.app k (endpoint 0 k)) (first_collapseFirst e)
    exact h.trans (CircleQuotient.quot_eq_of_const _ (fun _ _ ↦ rfl))⟩
  naturality k l θ := Pointed.Hom.ext (funext fun x ↦
    NatTrans.naturality_apply (collapseFirstRaw e) θ x)

instance endpointPair_dimension : endpointPair.{u}.HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    exact ⟨0, by omega, SimplexCategory.const _ _ 0, x, rfl⟩

instance endpointPair_finite : endpointPair.{u}.Finite := by
  apply SSet.finite_of_hasDimensionLT _ 1
  intro n _
  have : Finite (endpointPair.{u} _⦋n⦌) := inferInstanceAs (Finite (ULift.{u} (Fin 2)))
  infer_instance

instance shape_dimension (e : Equiv.Perm (Fin 2)) : (shape.{u} e).HasDimensionLT 2 := by
  apply SSet.hasDimensionLT_of_isColimit (pushoutIsPushout endpointPairIncl.{u} (attachment e))
  rintro (_ | _ | _) <;> dsimp [span]
  · exact (endpointPair.{u}).hasDimensionLT_of_le 1 2 (by omega)
  · infer_instance
  · infer_instance

instance shape_finite (e : Equiv.Perm (Fin 2)) : (shape.{u} e).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout endpointPairIncl.{u} (attachment e))
  rintro (_ | _ | _) <;> dsimp [span] <;> infer_instance

abbrev O : PtSSet.{u} := pointed (Equiv.swap 0 1)
abbrev P : PtSSet.{u} := pointed (Equiv.refl (Fin 2))
abbrev cO : O.{u} ⟶ ptCircle := collapseFirst (Equiv.swap 0 1)
abbrev c₁ : P.{u} ⟶ ptCircle := collapseFirst (Equiv.refl (Fin 2))

end StableAdams.FreeSequentialSpectra.TwoEdges
