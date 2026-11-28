module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.AlgebraicTopology.Quasicategory.Slice.ConeCollapse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite suffix core cones: precomposition, naturality, path pullbacks, the slice

* precomposition `C(A, P) × G_d(P) → G_d(A)` is associative and unital;
* naturality: an enriched functor `F : C → C'` induces `G_d(A) → G_{F d}(F A)`, restriction to a smaller
  suffix `K' ⊆ K` induces `G_d(A) → G_{d|K'}(A)` (the projection keeping exactly the faces of `K'`), and
  both commute with precomposition;
* `K = ⊥` gives `G_d(A) ≅ Δ[0]`;
* `H⁺, H⁻, H^J` are Kan, and the suffix slice `Q_d` is a quasicategory.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O}

lemma ysymm_app {X : SSet.{v}} {U V : SimplexCategoryᵒᵖ} (x : X.obj U) (s : (stdSimplex.obj U.unop : SSet.{v}).obj V) :
    (yonedaEquiv.symm x).app V s = X.map (stdSimplex.objEquiv s).op x := by
  rw [← stdSimplex.objEquiv.symm_apply_apply s, yonedaEquiv_symm_app_objEquiv_symm, Equiv.apply_symm_apply]

/-! ### Precomposition is associative and unital -/

/-- The identity `q`-simplex of `C(A, A)`. -/
abbrev idq (A : O) (U : SimplexCategoryᵒᵖ) : (EnrichedCategory.Hom (V := SSet.{v}) A A).obj U :=
  (eId SSet.{v} A).app U PUnit.unit

/-- **Unitality of precomposition**: `g ∘ id = g`. -/
theorem pre_id (A : O) {U : SimplexCategoryᵒᵖ} (g : (G K d A).obj U) :
    (pre K d A A).app U ((idq A U, g) : (EnrichedCategory.Hom (V := SSet.{v}) A A ⊗ G K d A : SSet.{v}).obj U) = g := by
  refine G_ext ?_
  funext t B h
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun sc => ?_)
  obtain ⟨s, c⟩ := sc
  rw [pre_val, Fam.pre_app, ysymm_app]
  erw [← NatTrans.naturality_apply (eId SSet.{v} A)]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{v} A (ob K d t h.vert)) V)
    ((g.1 t B h).app V ((s, c) : (stdSimplex.obj U.unop ⊗ Cb.{v} B : SSet.{v}).obj V))

/-! ### `K = ⊥` -/

/-! ### Restriction of the suffix diagram -/

/-! ### Enriched functors -/

/-! ### The path pullbacks are Kan -/

section Paths

lemma eval_eq_evalAt (W : SSet.{v}) (i : Fin 2) :
    FunComplex.eval W i = evalAt Δ[1] W (stdSimplex.obj₀Equiv.symm i) := by
  ext U h
  change yonedaEquiv (FunComplex.vertexSection i U.unop ≫ h) = yonedaEquiv (lift (SSet.const _) (𝟙 _) ≫ h)
  congr 2

variable (hKan : ∀ a b : O, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b))
include hKan

end Paths

/-! ### The suffix slice is a quasicategory -/

variable (K d) in
/-- **`Q_d = (N_hc C)_{/d}` is a quasicategory** for a locally Kan `C` (the finite-suffix theorem over
the point; for `K = ⊥` it is the nerve itself). -/
theorem Q_quasicategory (hKan : ∀ a b : O, KanComplex (EnrichedCategory.Hom (V := SSet.{v}) a b)) :
    Quasicategory (Q K d) := by
  have := CoherentHorn.hcNerve_quasicategory.{v, u} (O := O) hKan
  exact (ConeCollapse.quasicategories _ K d).1

end SufCone

end StableAdams.SectionedFibrationClassification
