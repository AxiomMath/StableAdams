module

public import StableAdams.AlgebraicTopology.SimplicialSet.FullSubcomplex
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.MarkedRestriction
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open SSet

namespace StableAdams.PicardGammaSpace.FullCore

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.SectionedFibrationClassification.QCat

variable {X : SSet.{u}}

theorem isFull_full (P : X _⦋0⦌ → Prop) : IsFull (TermFam.full P) := by
  intro U s hs v
  have hv : v = SimplexCategory.const ⦋0⦌ U.unop (v.toOrderHom 0) := by
    ext i : 3
    obtain rfl := Fin.fin_one_eq_zero i
    rfl
  rw [hv]
  exact (TermFam.mem_full_zero_iff _).1 (hs _)

instance full_quasicategory [X.Quasicategory] (P : X _⦋0⦌ → Prop) :
    (TermFam.full P : SSet.{u}).Quasicategory := by
  let := TermFam.full_innerFibration (terminal.from X) P
  exact quasicategory_of_innerFibration ((TermFam.full P).ι ≫ terminal.from X)

variable {S : X.Subcomplex}

lemma lmap_simplex_mem (hS : IsFull S) (x y : (S : SSet.{u}) _⦋0⦌)
    {U : SimplexCategoryᵒᵖ} (s : (LMap x.1 y.1).obj U) :
    s.1 ∈ S.obj (op ⦋U.unop.len + 1⦌) := by
  apply hS
  intro k
  induction k using Fin.cases with
  | zero =>
    rw [s.2.1]
    exact x.2
  | succ k =>
    have hv : SimplexCategory.const ⦋0⦌ ⦋U.unop.len + 1⦌ k.succ =
        SimplexCategory.const ⦋0⦌ ⦋U.unop.len⦌ k ≫ SimplexCategory.δ 0 := by
      ext i : 3
      rfl
    rw [hv, op_comp, Functor.map_comp_apply, s.2.2,
      ← Functor.map_comp_apply, ← op_comp]
    have hc : SimplexCategory.const ⦋0⦌ ⦋U.unop.len⦌ k ≫
        SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0 = 𝟙 _ := by
      ext i : 3
      exact Subsingleton.elim _ _
    rw [hc, op_id, Functor.map_id_apply]
    exact y.2

variable [X.Quasicategory] [(S : SSet.{u}).Quasicategory]

lemma equivEdge_iff (hS : IsFull S) (s : (S : SSet.{u}) _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' s) ↔ IsEquivEdge (SSet.Edge.mk' s.1) := by
  have hyo : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s) = s := Equiv.apply_symm_apply _ _
  have hval : SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ S.ι) = s.1 := by
    rw [SSet.yonedaEquiv_comp, hyo]
    rfl
  constructor
  · intro hs
    have he : EqE (SSet.yonedaEquiv.symm s) :=
      (isEquivEdge_congr (SSet.Edge.mk' s) (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s))) hyo.symm).1 hs
    exact (isEquivEdge_congr (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ S.ι))) (SSet.Edge.mk' s.1) hval).1 (eqE_comp _ S.ι he)
  · intro hs
    have he : EqE (SSet.yonedaEquiv.symm s ≫ S.ι) :=
      (isEquivEdge_congr (SSet.Edge.mk' s.1) (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s ≫ S.ι))) hval.symm).1 hs
    exact (isEquivEdge_congr (SSet.Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s))) (SSet.Edge.mk' s) hyo).1 (eqE_of_full hS _ he)

theorem core_eq_preimage (hS : IsFull S) :
    core (S : SSet.{u}) = (core X).preimage S.ι := by
  ext U s
  change (∀ α : ⦋1⦌ ⟶ U.unop,
    IsEquivEdge (SSet.Edge.mk' ((S : SSet.{u}).map α.op s))) ↔
    ∀ α : ⦋1⦌ ⟶ U.unop, IsEquivEdge (SSet.Edge.mk' (X.map α.op s.1))
  exact forall_congr' fun α => equivEdge_iff hS _

lemma eqRel_iff_iso (x y : X _⦋0⦌) :
    EqRel X x y ↔
      Nonempty ((Truncated.HomotopyCategory₂.mk x : h2 X) ≅
        Truncated.HomotopyCategory₂.mk y) := by
  constructor
  · rintro ⟨e, he⟩
    exact ⟨@asIso _ _ _ _ (cls e) he⟩
  · rintro ⟨e⟩
    obtain ⟨f, hf⟩ := cls_surjective e.hom
    refine ⟨f, ?_⟩
    change IsIso (cls f)
    rw [hf]
    infer_instance

theorem core_components_iff (hS : IsFull S) (x y : (S : SSet.{u}) _⦋0⦌) :
    SSet.π₀.mk (cv x) = SSet.π₀.mk (cv y) ↔
      Nonempty ((Truncated.HomotopyCategory₂.mk x.1 : h2 X) ≅
        Truncated.HomotopyCategory₂.mk y.1) := by
  rw [core_π₀_iff, ← eqRel_iff_iso, ← eqRel_iff_iso]
  exact ⟨eqRel_map S.ι, eqRel_full hS x y⟩

end StableAdams.PicardGammaSpace.FullCore
