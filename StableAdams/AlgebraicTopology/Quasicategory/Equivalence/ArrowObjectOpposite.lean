module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Opposite
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory

@[expose] public section

/-!
# Reversal of equivalence-arrow objects

Reversal of paths `(Y^I)ᵒᵖ → (Yᵒᵖ)^I`, `h ↦ h ∘ (rev × rev)`, is an isomorphism, natural in `Y`,
interchanging the endpoint evaluations; it restricts to a natural isomorphism
`EqArr(Y)ᵒᵖ ≅ EqArr(Yᵒᵖ)` interchanging endpoint `0` and endpoint `1`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification
namespace QCat
universe u
open SSet FunComplex

/-- The reversal `Δ[1] × Δ[n] → (Δ[1] × Δ[n])ᵒᵖ`. -/
noncomputable def rIso (n : SimplexCategory) :
    (Δ[1] ⊗ stdSimplex.obj n : SSet.{u}) ≅ opFunctor.obj (Δ[1] ⊗ stdSimplex.obj n) :=
  ((stdSimplex.opIso _).symm ⊗ᵢ (stdSimplex.opIso n).symm) ≪≫ Functor.Monoidal.μIso opFunctor _ _

/-- The reversal `Δ[1] × Δ[n] → (Δ[1] × Δ[n])ᵒᵖ`. -/
noncomputable abbrev rI (n : SimplexCategory) :
    (Δ[1] ⊗ stdSimplex.obj n : SSet.{u}) ⟶ opFunctor.obj (Δ[1] ⊗ stdSimplex.obj n) := (rIso n).hom

/-- A simplex of `(Y^I)ᵒᵖ` as a map. -/
abbrev pth {Y : SSet.{u}} {U : SimplexCategoryᵒᵖ} (h : (pathObj Y).op.obj U) : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ Y :=
  opObjEquiv h

variable (Y : SSet.{u})

/-- **The reversal of paths** `(Y^I)ᵒᵖ → (Yᵒᵖ)^I`. -/
noncomputable def pathRev : (pathObj Y).op ⟶ pathObj (Y.op) where
  app U := ↾fun h => rI U.unop ≫ opFunctor.map (pth h)
  naturality U V θ := by
    refine ConcreteCategory.hom_ext _ _ fun h => ?_
    refine NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => ?_)
    change (pth h).app _ _ = (pth h).app _ _
    congr 1
    apply Prod.ext
    · rfl
    · apply stdSimplex.ext
      intro j
      change (θ.unop.toOrderHom (((stdSimplex.objEquiv t).toOrderHom j.rev).rev.rev)).rev =
        (θ.unop.toOrderHom ((stdSimplex.objEquiv t).toOrderHom j.rev)).rev
      rw [Fin.rev_rev]


lemma pathRev_app {U : SimplexCategoryᵒᵖ} (h : (pathObj Y).op.obj U) :
    (pathRev Y).app U h = rI.{u} U.unop ≫ opFunctor.map (pth h) := rfl

instance : IsIso (pathRev Y) := by
  have F := opEquivalence.{u}.fullyFaithfulFunctor
  have : ∀ U, IsIso ((pathRev Y).app U) := fun U => by
    rw [isIso_iff_bijective]
    refine ⟨fun h h' e => ?_, fun g => ?_⟩
    · have e' : opFunctor.map (pth h) = opFunctor.map (pth h') :=
        (cancel_epi (rI.{u} U.unop)).1 e
      exact opObjEquiv.injective (F.map_injective e')
    · refine ⟨opObjEquiv.symm (F.preimage ((rIso.{u} U.unop).inv ≫ g)), ?_⟩
      change rI.{u} U.unop ≫ opFunctor.map (F.preimage ((rIso.{u} U.unop).inv ≫ g)) = g
      rw [show opFunctor.map (F.preimage ((rIso.{u} U.unop).inv ≫ g)) = (rIso.{u} U.unop).inv ≫ g from F.map_preimage _]
      exact (rIso.{u} U.unop).hom_inv_id_assoc (g : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ Y.op)
  exact NatIso.isIso_of_isIso_app _

/-- Postcomposition `Y^I → Y'^I`. -/
def pathPost {Y' : SSet.{u}} (φ : Y ⟶ Y') : pathObj Y ⟶ pathObj Y' where
  app U := ↾fun h => h ≫ φ
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun h => by
    change ((Δ[1] ◁ stdSimplex.map θ.unop) ≫ h) ≫ φ = (Δ[1] ◁ stdSimplex.map θ.unop) ≫ (h ≫ φ)
    exact Category.assoc _ _ _

/-- **Reversal of paths interchanges the endpoints.** -/
lemma pathRev_eval (i : Fin 2) : pathRev Y ≫ eval (Y.op) i = opFunctor.map (eval Y i.rev) :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun h => by
    change (pth h).app _ _ = (pth h).app _ _
    congr 1
    apply Prod.ext
    · apply stdSimplex.ext
      intro j
      change (i.rev) = i.rev
      rfl
    · apply stdSimplex.ext
      intro j
      change ((j.rev).rev) = j
      rw [Fin.rev_rev])


/-- **The vertices of a reversed path** are the reversed vertices in reverse order. -/
lemma vertexOf_pathRev {U : SimplexCategoryᵒᵖ} (σ : (pathObj Y).op.obj U) (k : Fin (U.unop.len + 1)) :
    vertexOf ((pathRev Y).app U σ) k =
      (pathRev Y).app (op ⦋0⦌) (opObjEquiv.symm (vertexOf (opObjEquiv σ : (pathObj Y).obj U) k.rev)) := by
  unfold vertexOf
  rw [← NatTrans.naturality_apply]
  congr 1

/-- The edge of a reversed vertex is the same `1`-simplex. -/
lemma vertexEdgeSimplex_pathRev (p : (pathObj Y).op _⦋0⦌) :
    opObjEquiv (vertexEdgeSimplex ((pathRev Y).app _ p)) = vertexEdgeSimplex (opObjEquiv p : (pathObj Y) _⦋0⦌) := by
  change (pth p).app _ _ = (pth p).app _ _
  congr 1
  apply Prod.ext
  · apply stdSimplex.ext
    intro j
    change ((j.rev).rev) = j
    rw [Fin.rev_rev]
  · apply stdSimplex.ext
    intro j
    exact Subsingleton.elim (α := Fin 1) _ _

variable {Y} in
lemma isEquivEdge_congr {X : SSet.{u}} [X.Quasicategory] {a b a' b' : X _⦋0⦌} (e : X.Edge a b) (e' : X.Edge a' b')
    (h : e.edge = e'.edge) : IsEquivEdge e ↔ IsEquivEdge e' := by
  obtain rfl : a = a' := by rw [← e.src_eq, ← e'.src_eq, h]
  obtain rfl : b = b' := by rw [← e.tgt_eq, ← e'.tgt_eq, h]
  obtain rfl : e = e' := SSet.Edge.ext h
  rfl

variable [Y.Quasicategory]

lemma isEquivEdge_pathRev (p : (pathObj Y).op _⦋0⦌) :
    IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex ((pathRev Y).app _ p))) ↔
      IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex (opObjEquiv p : (pathObj Y) _⦋0⦌))) := by
  rw [isEquivEdge_op_iff]
  exact isEquivEdge_congr _ _ (vertexEdgeSimplex_pathRev Y p)

/-- **Reversal preserves and reflects `EqArr`.** -/
lemma mem_eqArr_pathRev {U : SimplexCategoryᵒᵖ} (σ : (pathObj Y).op.obj U) :
    (pathRev Y).app U σ ∈ (EqArr (X := Y.op)).obj U ↔ (opObjEquiv σ : (pathObj Y).obj U) ∈ (EqArr (X := Y)).obj U := by
  change (∀ k, _) ↔ (∀ k, _)
  constructor
  · intro h k
    have := h k.rev
    rw [vertexOf_pathRev, isEquivEdge_pathRev, Fin.rev_rev] at this
    exact this
  · intro h k
    rw [vertexOf_pathRev, isEquivEdge_pathRev]
    exact h _


/-- The reversal `EqArr(Y)ᵒᵖ → EqArr(Yᵒᵖ)`. -/
noncomputable def eqArrRev : opFunctor.obj (EqArr (X := Y) : SSet.{u}) ⟶ (EqArr (X := Y.op) : SSet.{u}) :=
  Subcomplex.lift (opFunctor.map (EqArr (X := Y)).ι ≫ pathRev Y) (by
    rintro U _ ⟨x, rfl⟩
    exact (mem_eqArr_pathRev Y _).2 (opObjEquiv x).2)

lemma eqArrRev_ι : eqArrRev Y ≫ (EqArr (X := Y.op)).ι = opFunctor.map (EqArr (X := Y)).ι ≫ pathRev Y := rfl

instance : IsIso (eqArrRev Y) := by
  have : ∀ U, IsIso ((eqArrRev Y).app U) := fun U => by
    rw [isIso_iff_bijective]
    have hb := (isIso_iff_bijective ((pathRev Y).app U)).1 inferInstance
    refine ⟨fun x y e => ?_, fun z => ?_⟩
    · have e' := congrArg Subtype.val e
      exact opObjEquiv.injective (Subtype.ext (opObjEquiv.injective (hb.1 e')))
    · obtain ⟨σ, hσ⟩ := hb.2 z.1
      have hm : (opObjEquiv σ : (pathObj Y).obj U) ∈ (EqArr (X := Y)).obj U :=
        (mem_eqArr_pathRev Y σ).1 (hσ ▸ z.2)
      exact ⟨opObjEquiv.symm ⟨_, hm⟩, Subtype.ext hσ⟩
  exact NatIso.isIso_of_isIso_app _

/-- **`EqArr(Y)ᵒᵖ ≅ EqArr(Yᵒᵖ)`.** -/
noncomputable def eqArrOpIso : opFunctor.obj (EqArr (X := Y) : SSet.{u}) ≅ (EqArr (X := Y.op) : SSet.{u}) :=
  asIso (eqArrRev Y)

/-- **The isomorphism interchanges endpoint `0` and endpoint `1`.** -/
theorem eqArrOpIso_eval (i : Fin 2) :
    (eqArrOpIso Y).hom ≫ eqArrEval (X := Y.op) i = opFunctor.map (eqArrEval (X := Y) i.rev) := by
  change eqArrRev Y ≫ (EqArr (X := Y.op)).ι ≫ eval (Y.op) i = _
  rw [← Category.assoc, eqArrRev_ι, Category.assoc, pathRev_eval, eqArrEval, Functor.map_comp]

/-! ### Naturality -/

variable {Y} {Y' : SSet.{u}} [Y'.Quasicategory] (φ : Y ⟶ Y')

omit [Y.Quasicategory] [Y'.Quasicategory] in
lemma vertexEdgeSimplex_pathPost (p : (pathObj Y) _⦋0⦌) :
    vertexEdgeSimplex ((pathPost Y φ).app _ p) = φ.app _ (vertexEdgeSimplex p) := rfl

omit [Y.Quasicategory] [Y'.Quasicategory] in
lemma vertexOf_pathPost {U : SimplexCategoryᵒᵖ} (σ : (pathObj Y).obj U) (k : Fin (U.unop.len + 1)) :
    vertexOf ((pathPost Y φ).app U σ) k = (pathPost Y φ).app _ (vertexOf σ k) :=
  (NatTrans.naturality_apply (pathPost Y φ) _ σ).symm

/-- Maps of quasicategories preserve equivalence edges. -/
lemma isEquivEdge_map {a b : Y _⦋0⦌} {e : Y.Edge a b} (he : IsEquivEdge e) : IsEquivEdge (e.map φ) := by
  have : IsIso (cls e) := he
  change IsIso (cls (e.map φ))
  rw [← hMap_cls]
  exact Functor.map_isIso _ _

/-- **`EqArr` is functorial** in maps of quasicategories. -/
noncomputable def eqArrMap : (EqArr (X := Y) : SSet.{u}) ⟶ (EqArr (X := Y') : SSet.{u}) :=
  Subcomplex.lift ((EqArr (X := Y)).ι ≫ pathPost Y φ) (by
    rintro U _ ⟨x, rfl⟩ k
    change IsEquivEdge (SSet.Edge.mk' (vertexEdgeSimplex (vertexOf ((pathPost Y φ).app U x.1) k)))
    rw [vertexOf_pathPost, vertexEdgeSimplex_pathPost]
    exact (isEquivEdge_congr ((SSet.Edge.mk' _).map φ) (SSet.Edge.mk' (φ.app _ (vertexEdgeSimplex (vertexOf x.1 k)))) rfl).1 (isEquivEdge_map φ (x.2 k)))

end QCat
end StableAdams.SectionedFibrationClassification
