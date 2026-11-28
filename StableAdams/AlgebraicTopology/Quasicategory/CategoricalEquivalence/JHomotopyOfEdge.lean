module

public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedSubobject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.AlgebraicTopology.Quasicategory.OuterHorn.MarkedRectangle
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivalence edges under isomorphisms and full subcomplexes; `J`-homotopies from edges

* maps of quasicategories preserve equivalence edges, and isomorphisms reflect them;
* in a full simplicial subset (a simplex belongs iff its vertices do), an edge is an equivalence iff it
  is one in the ambient quasicategory (the inverse triangles have their vertices in the subset);
* an equivalence edge of `Y^K` between `a, b : K → Y` gives an actual `J`-homotopy `a ≃ b`
  (walking-inverse extension, then uncurrying).

Supporting API for `all-target-class-tests-full-functor-upgrade`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CTest

open SSet FunComplex QCat PW MarkedFun Core

/-- An edge, as a map `Δ[1] → X`, is an equivalence. -/
abbrev EqE {X : SSet.{u}} [X.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv e))

lemma eqE_comp {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (e : (Δ[1] : SSet.{u}) ⟶ X) (φ : X ⟶ Y)
    (he : EqE e) : EqE (e ≫ φ) :=
  (isEquivEdge_congr ((SSet.Edge.mk' (SSet.yonedaEquiv e)).map φ) (SSet.Edge.mk' (SSet.yonedaEquiv (e ≫ φ)))
    (SSet.yonedaEquiv_comp e φ).symm).1
    (isEquivEdge_map φ he)

/-- A **full** simplicial subset: a simplex belongs iff all its vertices do. -/
def IsFull {X : SSet.{u}} (S : X.Subcomplex) : Prop :=
  ∀ {U : SimplexCategoryᵒᵖ} (σ : X.obj U),
    (∀ k : Fin (U.unop.len + 1), X.map (SimplexCategory.const ⦋0⦌ U.unop k).op σ ∈ S.obj (op ⦋0⦌)) →
      σ ∈ S.obj U

lemma vertex_face (i : Fin 3) (k : Fin 2) :
    (SSet.stdSimplex.δ i).app (op ⦋0⦌) (stdSimplex.const 1 k (op ⦋0⦌)) =
      (stdSimplex.const 2 (i.succAbove k) (op ⦋0⦌) : (Δ[2] : SSet.{u}) _⦋0⦌) :=
  FFB.vertex_ext rfl

/-- A `2`-simplex with two faces in a full subset lies in it. -/
lemma lift2 {X : SSet.{u}} {S : X.Subcomplex} (hS : IsFull S) (α : (Δ[2] : SSet.{u}) ⟶ X) {i j : Fin 3}
    (hij : i ≠ j) (mi mj : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u}))
    (hi : SSet.stdSimplex.δ i ≫ α = mi ≫ S.ι) (hj : SSet.stdSimplex.δ j ≫ α = mj ≫ S.ι) :
    ∃ αS : (Δ[2] : SSet.{u}) ⟶ (S : SSet.{u}), αS ≫ S.ι = α := by
  have face : ∀ (l : Fin 3) (m : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u})), SSet.stdSimplex.δ l ≫ α = m ≫ S.ι →
      ∀ k : Fin 2, α.app _ (stdSimplex.const 2 (l.succAbove k) (op ⦋0⦌)) ∈ S.obj _ := by
    intro l m hl k
    have := congrArg (fun F => F.app _ (stdSimplex.const 1 k (op ⦋0⦌))) hl
    change α.app _ ((SSet.stdSimplex.δ l).app _ _) = (m.app _ _).1 at this
    rw [vertex_face] at this
    rw [this]
    exact (m.app _ _).2
  have hv : ∀ x : (Δ[2] : SSet.{u}) _⦋0⦌, α.app _ x ∈ S.obj _ := by
    intro x
    rw [vertex_eq_const x]
    by_cases hvi : (stdSimplex.objEquiv x).toOrderHom 0 = i
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := (stdSimplex.objEquiv x).toOrderHom 0) (y := j)
        (by rw [hvi]; exact hij)
      rw [← hk]
      exact face j mj hj k
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (x := (stdSimplex.objEquiv x).toOrderHom 0) (y := i) hvi
      rw [← hk]
      exact face i mi hi k
  refine ⟨Subcomplex.lift α (by
    rintro U _ ⟨σ, rfl⟩
    apply hS
    intro k
    rw [← NatTrans.naturality_apply]
    exact hv _), rfl⟩

/-- **In a full subquasicategory, equivalence edges are the ambient ones.** -/
theorem eqE_of_full {X : SSet.{u}} [X.Quasicategory] {S : X.Subcomplex} [(S : SSet.{u}).Quasicategory]
    (hS : IsFull S) (e : (Δ[1] : SSet.{u}) ⟶ (S : SSet.{u})) (he : EqE (e ≫ S.ι)) : EqE e := by
  obtain ⟨g, α, β, h1, h2, h3, h4, h5, h6⟩ := MarkedRect.inverse_data _ he
  obtain ⟨αS, hα⟩ := lift2 hS α (i := 2) (j := 1) (by decide) e (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 1 ≫ e)
    h1 (by rw [h3]; simp only [Category.assoc])
  obtain ⟨βS, hβ⟩ := lift2 hS β (i := 0) (j := 1) (by decide) e (SSet.stdSimplex.σ 0 ≫ SSet.stdSimplex.δ 0 ≫ e)
    h5 (by rw [h6]; simp only [Category.assoc])
  apply isEquivEdge_of_inverse e (SSet.stdSimplex.δ 0 ≫ αS) αS βS
  · rw [← cancel_mono S.ι, Category.assoc, hα, h1]
  · rfl
  · rw [← cancel_mono S.ι, Category.assoc, hα, h3]; simp only [Category.assoc]
  · rw [← cancel_mono S.ι, Category.assoc, hβ, h4, Category.assoc, hα, h2]
  · rw [← cancel_mono S.ι, Category.assoc, hβ, h5]
  · rw [← cancel_mono S.ι, Category.assoc, hβ, h6]; simp only [Category.assoc]

/-- `E^A_W` is full. -/
lemma isFull_marked (A : SSet.{u}) (W : Set (A _⦋1⦌)) (E : SSet.{u}) [E.Quasicategory] :
    IsFull (markedFun A W E) := by
  intro U σ h k
  have := h k 0
  rwa [vertexAt_zero] at this

/-! ### `J`-homotopies from equivalence edges of `Y^K` -/

/-- A map `K → Y` as a vertex of `Y^K`. -/
abbrev toV {K Y : SSet.{u}} (a : K ⟶ Y) : (Fun K Y) _⦋0⦌ := fst K Δ[0] ≫ a

lemma yoneda_symm_stdSimplex {n : ℕ} {U : SimplexCategoryᵒᵖ} (t : (Δ[n] : SSet.{u}).obj U) :
    SSet.yonedaEquiv.symm t = SSet.stdSimplex.map (stdSimplex.objEquiv t) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact ((stdSimplex.map_objEquiv_symm (𝟙 _) _).trans (by simp)).symm

lemma curryM_eq {K E : SSet.{u}} {n : ℕ} (G : K ⊗ Δ[n] ⟶ E) :
    curryM G = SSet.yonedaEquiv.symm (G : (mapObj K E) _⦋n⦌) := by
  ext U t
  change (K ◁ SSet.yonedaEquiv.symm t) ≫ G = (K ◁ SSet.stdSimplex.map (stdSimplex.objEquiv t)) ≫ G
  rw [yoneda_symm_stdSimplex]

lemma uncurry_yoneda {K E : SSet.{u}} {n : ℕ} (G : K ⊗ Δ[n] ⟶ E) :
    uncurryM (SSet.yonedaEquiv.symm (G : (mapObj K E) _⦋n⦌)) = G := by
  rw [← curryM_eq, uncurry_curry]

lemma const_eq_toPt {K : SSet.{u}} (i : Fin 2) :
    (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌) : K ⟶ Δ[1]) =
      RelNerve.toPt K ≫ SSet.stdSimplex.δ (1 - i) := by
  apply FFB.ext_vertices
  intro x
  apply FFB.vertex_ext
  fin_cases i <;> rfl

/-- **An equivalence edge of `Y^K` from `a` to `b` gives a `J`-homotopy `a ≃ b`.** -/
theorem jHomotopy_of_edge {K Y : SSet.{u}} [Y.Quasicategory] (a b : K ⟶ Y) (e : (Fun K Y).Edge (toV a) (toV b))
    (he : IsEquivEdge e) : Nonempty (JHomotopy a b) := by
  let e' : (Δ[1] : SSet.{u}) ⟶ Fun K Y := SSet.yonedaEquiv.symm e.edge
  have he' : EqE e' := by
    refine (isEquivEdge_congr e _ ?_).1 he
    exact (Equiv.apply_symm_apply _ _).symm
  obtain ⟨E, hE⟩ := extend_to_J e' he'
  let ee : K ⊗ Δ[1] ⟶ Y := e.edge
  have hU : (K ◁ ΔJ) ≫ uncurryM E = ee := by
    rw [← uncurry_comp, hE]; exact uncurry_yoneda ee
  have hv : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (jVertex i)) ≫ uncurryM E =
      lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.δ (1 - i)) ≫ ee := by
    intro i
    rw [← hU, ← PfProps.ΔJ_vertex K i, const_eq_toPt]
    simp only [← Category.assoc]
    congr 1
  refine ⟨⟨uncurryM E, ?_, ?_⟩⟩
  · rw [hv]
    have hs := e.src_eq
    change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ ee = fst K Δ[0] ≫ a at hs
    change lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫
      ee = a
    rw [hs, lift_fst_assoc, Category.id_comp]
  · rw [hv]
    have hs := e.tgt_eq
    change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ ee = fst K Δ[0] ≫ b at hs
    change lift (𝟙 K) (RelNerve.toPt K) ≫ (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫
      ee = b
    rw [hs, lift_fst_assoc, Category.id_comp]

end CTest

end StableAdams.SectionedFibrationClassification
