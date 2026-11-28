module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedSubobject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked currying

The exchange isomorphism `(E^A)^K ≅ (E^K)^A` restricts to `(E^A_W)^K ≅ (E^K)^A_W`: both sides are the
maps `A × K × Δ[n] → E` inverting `W` at every vertex of `K × Δ[n]`, by the pointwise criterion.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace MarkedFun

open SSet FunComplex QCat PW

variable (A : SSet.{u}) (W : Set (A _⦋1⦌)) (E : SSet.{u}) [E.Quasicategory] (K : SSet.{u})

/-- The degeneracy `[1] → [0]`. -/
abbrev s10 : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌ := (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op

omit [E.Quasicategory] in
lemma evalAt_edge (k : K _⦋0⦌) (G : K ⊗ Δ[1] ⟶ E) :
    (evalAt k).app (op ⦋1⦌) G = G.app _ (pairS (K.map s10 k) (idS _)) := by
  change G.app _ ((lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _)).app _ (idS _)) = _
  congr 1

omit [E.Quasicategory] in
/-- **The key identity**: evaluating the swapped family at `k` on `w` at vertex `j`. -/
lemma key_identity {U : SimplexCategoryᵒᵖ} (f : K ⊗ SSet.stdSimplex.obj U.unop ⟶ Fun A E) (j : Fin (U.unop.len + 1))
    (w : A _⦋1⦌) (k : K _⦋0⦌) :
    (evalAt k).app _ (onEdge A (Fun K E) (vertexAt A (Fun K E) (swapMap (D := SSet.stdSimplex.obj U.unop) f) j) w) =
      onEdge A E (f.app _ (pairS k (stdSimplex.const U.unop.len j (op ⦋0⦌)))) w := by
  let c1 := (SSet.stdSimplex.obj U.unop).map s10 (stdSimplex.const U.unop.len j (op ⦋0⦌))
  have h1 : onEdge A (Fun K E) (vertexAt A (Fun K E) (swapMap (D := SSet.stdSimplex.obj U.unop) f) j) w =
      (K ◁ (SSet.yonedaEquiv (X := A ⊗ SSet.stdSimplex.obj U.unop) (n := ⦋1⦌)).symm (pairS w c1)) ≫
        σx K A _ ≫ uncurryM f := rfl
  rw [h1, evalAt_edge]
  have h2 : ((K ◁ (SSet.yonedaEquiv (X := A ⊗ SSet.stdSimplex.obj U.unop) (n := ⦋1⦌)).symm (pairS w c1)) ≫
        σx K A _ ≫ uncurryM f).app _ (pairS (K.map s10 k) (idS _)) =
      (uncurryM f).app _ (pairS w (pairS (K.map s10 k) c1)) := by
    exact congrArg (fun p : (A ⊗ SSet.stdSimplex.obj U.unop : SSet.{u}).obj (op ⦋1⦌) =>
      (uncurryM f).app _ (pairS (X := A) (Y := K ⊗ SSet.stdSimplex.obj U.unop) p.1
        (pairS (X := K) (Y := SSet.stdSimplex.obj U.unop) (K.map s10 k) p.2)))
      (SSet.yonedaEquiv_symm_app_id (pairS (X := A) (Y := SSet.stdSimplex.obj U.unop) w c1))
  rw [h2]
  change (f.app _ (pairS (K.map s10 k) c1) : A ⊗ Δ[1] ⟶ E).app _ (pairS w (idS _)) = _
  have h3 : pairS (X := K) (Y := SSet.stdSimplex.obj U.unop) (K.map s10 k) c1 =
      (K ⊗ SSet.stdSimplex.obj U.unop).map s10 (pairS k (stdSimplex.const U.unop.len j (op ⦋0⦌))) := rfl
  rw [h3, NatTrans.naturality_apply f s10]
  change (f.app _ (pairS k (stdSimplex.const U.unop.len j (op ⦋0⦌))) : A ⊗ Δ[0] ⟶ E).app _
    (pairS w ((SSet.stdSimplex.map s10.unop).app _ (idS _))) = _
  unfold onEdge
  congr 2

omit [E.Quasicategory] in
/-- A vertex of `E^A` is its own vertex `0`. -/
lemma vertexAt_zero (x : (Fun A E) _⦋0⦌) : vertexAt A E x 0 = x := by
  unfold vertexAt
  rw [show SimplexCategory.const ⦋0⦌ (op ⦋0⦌ : SimplexCategoryᵒᵖ).unop 0 = 𝟙 _ from by
    ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _, op_id, Functor.map_id_apply]

/-- Every vertex of `Δ[n]` is a constant vertex. -/
lemma vertex_eq_const {n : ℕ} (y : (Δ[n] : SSet.{u}) _⦋0⦌) :
    y = stdSimplex.const n ((stdSimplex.objEquiv y).toOrderHom 0) (op ⦋0⦌) :=
  FFB.vertex_ext rfl

/-- **The marked condition through the exchange**: `swapMap f` is a marked simplex of `(E^K)^A` iff
`f` is marked at every vertex of `K × Δ[n]`. -/
lemma swap_mem_iff {U : SimplexCategoryᵒᵖ} (f : K ⊗ SSet.stdSimplex.obj U.unop ⟶ Fun A E) :
    swapMap (D := SSet.stdSimplex.obj U.unop) f ∈ (markedFun A W (Fun K E)).obj U ↔
      ∀ (k : K _⦋0⦌) (j : Fin (U.unop.len + 1)),
        IsMarked A W E (f.app _ (pairS k (stdSimplex.const U.unop.len j (op ⦋0⦌)))) := by
  constructor
  · intro h k j w hw
    have := (isEquivEdge_fun_iff _).1 (h j w hw) k
    rwa [key_identity] at this
  · intro h j w hw
    refine (isEquivEdge_fun_iff _).2 fun k => ?_
    rw [key_identity]
    exact h k j w hw

/-- Vertices of a map into `E^A`: membership of all its simplices in `E^A_W`. -/
lemma lift_cond_iff {X : SSet.{u}} (f : X ⟶ Fun A E) :
    (∀ (V : SimplexCategoryᵒᵖ) (x : X.obj V), f.app V x ∈ (markedFun A W E).obj V) ↔
      ∀ y : X _⦋0⦌, IsMarked A W E (f.app _ y) := by
  constructor
  · intro h y
    have := h _ y 0
    rwa [vertexAt_zero] at this
  · intro h V x i
    change IsMarked A W E ((Fun A E).map _ (f.app V x))
    rw [← NatTrans.naturality_apply]
    exact h _

lemma vertices_iff {U : SimplexCategoryᵒᵖ} (f : K ⊗ SSet.stdSimplex.obj U.unop ⟶ Fun A E) :
    (∀ y : (K ⊗ SSet.stdSimplex.obj U.unop : SSet.{u}) _⦋0⦌, IsMarked A W E (f.app _ y)) ↔
      ∀ (k : K _⦋0⦌) (j : Fin (U.unop.len + 1)),
        IsMarked A W E (f.app _ (pairS k (stdSimplex.const U.unop.len j (op ⦋0⦌)))) := by
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n => ?_
  constructor
  · intro h k j; exact h _
  · rintro h ⟨k, y⟩
    have := h k ((stdSimplex.objEquiv y).toOrderHom 0)
    rwa [← vertex_eq_const] at this

/-- The forward map on simplices. -/
noncomputable def toSwap {U : SimplexCategoryᵒᵖ} (g : (Fun K (markedFun A W E : SSet.{u})).obj U) :
    (markedFun A W (Fun K E) : SSet.{u}).obj U :=
  let g' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ (markedFun A W E : SSet.{u}) := g
  ⟨swapMap (D := SSet.stdSimplex.obj U.unop) (g' ≫ (markedFun A W E).ι),
    (swap_mem_iff A W E K (g' ≫ (markedFun A W E).ι)).2 ((vertices_iff A W E K _).1
      ((lift_cond_iff A W E _).1 fun V x => (g'.app V x).2))⟩

/-- The inverse map on simplices. -/
noncomputable def ofSwap {U : SimplexCategoryᵒᵖ} (h : (markedFun A W (Fun K E) : SSet.{u}).obj U) :
    (Fun K (markedFun A W E : SSet.{u})).obj U :=
  (Subcomplex.lift (swapMap (D := SSet.stdSimplex.obj U.unop) (K := A) h.1) (by
    rintro V _ ⟨x, rfl⟩
    let h1 : A ⊗ SSet.stdSimplex.obj U.unop ⟶ Fun K E := h.1
    have hm : swapMap (D := SSet.stdSimplex.obj U.unop) (swapMap (K := A) h1) ∈ (markedFun A W (Fun K E)).obj U := by
      rw [swapMap_swapMap]; exact h.2
    exact (lift_cond_iff A W E _).2 ((vertices_iff A W E K _).2 ((swap_mem_iff A W E K _).1 hm)) V x) : K ⊗ SSet.stdSimplex.obj U.unop ⟶ (markedFun A W E : SSet.{u}))

/-- **Marked currying**: `(E^A_W)^K ≅ (E^K)^A_W`. -/
noncomputable def curryIso : Fun K (markedFun A W E : SSet.{u}) ≅ (markedFun A W (Fun K E) : SSet.{u}) :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := toSwap A W E K
      invFun := ofSwap A W E K
      left_inv := fun g => by
        let g' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ (markedFun A W E : SSet.{u}) := g
        change Subcomplex.lift _ _ = g'
        rw [← cancel_mono (markedFun A W E).ι]
        exact (Subcomplex.lift_ι _ _).trans (swapMap_swapMap _)
      right_inv := fun h => by
        apply Subtype.ext
        change swapMap (Subcomplex.lift _ _ ≫ (markedFun A W E).ι) = h.1
        exact (congrArg swapMap (Subcomplex.lift_ι _ _)).trans (swapMap_swapMap _) }) (by
    intro U V θ
    ext g
    apply Subtype.ext
    let g' : K ⊗ SSet.stdSimplex.obj U.unop ⟶ (markedFun A W E : SSet.{u}) := g
    change swapMap (((K ◁ SSet.stdSimplex.map θ.unop) ≫ g') ≫ (markedFun A W E).ι) =
      (A ◁ SSet.stdSimplex.map θ.unop) ≫ swapMap (g' ≫ (markedFun A W E).ι)
    exact (congrArg swapMap (Category.assoc _ _ _)).trans (swapMap_natural _ _))

lemma curryIso_hom_app {U : SimplexCategoryᵒᵖ} (g : (Fun K (markedFun A W E : SSet.{u})).obj U) :
    ((curryIso A W E K).hom.app U g).1 =
      swapMap (D := SSet.stdSimplex.obj U.unop) ((g : K ⊗ SSet.stdSimplex.obj U.unop ⟶ _) ≫ (markedFun A W E).ι) := rfl

end MarkedFun

end StableAdams.SectionedFibrationClassification
