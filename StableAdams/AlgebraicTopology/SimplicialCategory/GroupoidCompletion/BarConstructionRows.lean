module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.OverCategory
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Translation
public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.BarConstruction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Product
import StableAdams.AlgebraicTopology.SimplicialSet.StdSimplexZero
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Detection
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of `N(C_• ↓ y) → N(C_•)`

For a simplicial category `C` and an object `y`:

* `degCh b q`: the constant (degenerate) image in `C_q` of a chain `b` of `C_0`;
* `inclB y b : C(b_k, y) ⟶ N_k(C_• ↓ y)`, `f ↦ (b, f)`, a map of simplicial sets (inner index);
* `inclB_outer`: under an outer operator `θ`, `inclB` becomes pre-composition with the vertex
  `b(θ(k') → k)` followed by `inclB` of `θ^* b`;
* `isPullback_inclB0`: `C(x, y) → N_0(C_• ↓ y)` is the fibre of the projection over the vertex `x`;
* `isSharp_proj0`, **`isSharp_projB`**: every row `N_k(C_• ↓ y) → N_k(C_•)` is sharp;
* `isPullback_inclB`: `C(b_k, y)` is the fibre of the `k`-th row over the vertex `b`.
-/

open CategoryTheory Opposite Simplicial Limits

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- The degenerate image in `C_q` of a chain of `C_0`. -/
abbrev degCh {k : ℕ} (b : ComposableArrows (Deg C 0) k) (q : ℕ) : ComposableArrows (Deg C q) k :=
  b ⋙ opF (toZeroD q)

lemma degCh_opF {k p q : ℕ} (b : ComposableArrows (Deg C 0) k)
    (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) : degCh b q ⋙ opF θ = degCh b p := by
  rw [Functor.assoc, ← opF_comp, comp_toZeroD]

/-- An object of `C_q`, as an object of `C`. -/
abbrev unDeg {q : ℕ} (x : Deg C q) : C := x

variable (y : C)

/-- **`f ↦ (b, f)`**: the inclusion of `C(b_k, y)` into `N_k(C_• ↓ y)`. -/
def inclB {k : ℕ} (b : ComposableArrows (Deg C 0) k) :
    (EnrichedCategory.Hom (V := SSet.{u}) (unDeg (b.obj (Fin.last k))) y) ⟶
      (overB C y).obj (op ⦋k⦌) where
  app q := TypeCat.ofHom fun f => toOv (Y := toDeg q.unop.len y) (degCh b q.unop.len) f
  naturality q q' θ := by
    ext f
    exact ((toOv_post (opF θ.unop) _ _).trans (toOv_congr (degCh_opF b θ.unop) HEq.rfl)).symm

lemma inclB_app {k : ℕ} (b : ComposableArrows (Deg C 0) k) (q : SimplexCategoryᵒᵖ)
    (f : (EnrichedCategory.Hom (V := SSet.{u}) (unDeg (b.obj (Fin.last k))) y).obj q) :
    (inclB y b).app q f = toOv (Y := toDeg q.unop.len y) (degCh b q.unop.len) f := rfl

/-- The reindexing functor of an outer operator on chains. -/
abbrev reidx {k k' : ℕ} (θ : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) :
    Fin (k' + 1) ⥤ Fin (k + 1) :=
  (SimplexCategory.toCat.map θ).toFunctor

/-- The vertex `b(θ(k') → k)` of `C(b_{θ(k')}, b_k)`. -/
def lastArr {k k' : ℕ} (b : ComposableArrows (Deg C 0) k)
    (θ : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) :
    (EnrichedCategory.Hom (V := SSet.{u}) (unDeg (b.obj ((reidx θ).obj (Fin.last k'))))
      (unDeg (b.obj (Fin.last k)))) _⦋0⦌ :=
  b.map (homOfLE (Fin.le_last ((reidx θ).obj (Fin.last k'))))

/-- **Outer operators on `inclB`**: `θ^* (b, f) = (θ^* b, f ∘ b(θ(k') → k))`. -/
theorem inclB_outer {k k' : ℕ} (b : ComposableArrows (Deg C 0) k)
    (θ : SimplexCategory.mk k' ⟶ SimplexCategory.mk k) :
    inclB y b ≫ (overB C y).map θ.op =
      InvertibleVertexTranslation.preV y (lastArr b θ) ≫ inclB y (reidx θ ⋙ b) := by
  ext q f
  exact (toOv_whisker (reidx θ) _ _).trans (toOv_congr rfl HEq.rfl)

/-- The vertex of `N_k(C_•)` given by a chain of `C_0`. -/
abbrev vtxB {k : ℕ} (b : ComposableArrows (Deg C 0) k) : ((nerveB C).obj (op ⦋k⦌)) _⦋0⦌ := b

/-- **The fibre of `N_0(C_• ↓ y) → N_0(C_•)` over a vertex `b₀` is `C(b₀, y)`.** -/
theorem isPullback_inclB0 (b₀ : ComposableArrows (Deg C 0) 0) :
    IsPullback (inclB y b₀) (SSet.stdSimplex.isTerminalObj₀.from _) ((projB C y).app (op ⦋0⦌))
      (SSet.const (vtxB b₀)) := by
  refine PointedSimplicialSetModel.isPullback_of_app (by ext q f; rfl) fun q => ?_
  rw [Types.isPullback_iff]
  refine ⟨by ext f; rfl, ?_, ?_⟩
  · rintro f₁ f₂ ⟨h, -⟩
    have h' := congr_arg_heq (fun K : ComposableArrows (Over (toDeg q.unop.len y)) 0 =>
      (K.obj (Fin.last 0)).hom) h
    have e₁ := toOv_last_hom (Y := toDeg q.unop.len y) (degCh b₀ q.unop.len) f₁
    have e₂ := toOv_last_hom (Y := toDeg q.unop.len y) (degCh b₀ q.unop.len) f₂
    exact eq_of_heq ((heq_of_eq e₁.symm).trans (h'.trans (heq_of_eq e₂)))
  · intro K z hK
    change K ⋙ Over.forget _ = degCh b₀ q.unop.len at hK
    have e : (degCh b₀ q.unop.len).obj (Fin.last 0) = (K.obj (Fin.last 0)).left :=
      (Functor.congr_obj hK (Fin.last 0)).symm
    refine ⟨eqToHom e ≫ (K.obj (Fin.last 0)).hom, ?_, Subsingleton.elim _ _⟩
    exact (toOv_congr hK.symm (eqToHom_comp_heq _ _)).trans (eq_toOv K).symm

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel in
/-- **The degree-`0` row `N_0(C_• ↓ y) → N_0(C_•)` is sharp.** -/
theorem isSharp_proj0 : IsSharp ((projB C y).app (op ⦋0⦌)) := by
  refine MappingComplexComponents.isSharp_of_simplex_lifts _ fun n b => ?_
  let G : ComposableArrows (Deg C n.len) 0 := SSet.yonedaEquiv b
  let b₀ : ComposableArrows (Deg C 0) 0 := ComposableArrows.mk₀ (G.obj 0 : C)
  refine ⟨_, _, inclB y b₀, _, SSet.const (vtxB b₀), SSet.stdSimplex.isTerminalObj₀.from _,
    isPullback_inclB0 y b₀, SegalSpectrification.isSharp_toPoint _, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.comp_const]
  exact ComposableArrows.ext₀ rfl

/-- **`N_k(C_• ↓ y)` is the pullback of the degree-`0` row along the last vertex.** -/
theorem isPullback_rowLast (k : ℕ) :
    IsPullback ((overB C y).map (lastV k).op) ((projB C y).app (op ⦋k⦌))
      ((projB C y).app (op ⦋0⦌)) ((nerveB C).map (lastV k).op) :=
  PointedSimplicialSetModel.isPullback_of_app (by ext; rfl) fun q =>
    isPullback_over_last (Deg C q.unop.len) (toDeg q.unop.len y) k

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel in
/-- **Every row `N_k(C_• ↓ y) → N_k(C_•)` is sharp.** -/
theorem isSharp_projB (k : ℕ) : IsSharp ((projB C y).app (op ⦋k⦌)) :=
  SignedWordHammockDiagram.Sharp.IsSharp.of_isPullback (isPullback_rowLast y k) (isSharp_proj0 y)

/-- **The fibre of the `k`-th row over a vertex `b` is `C(b_k, y)`.** -/
theorem isPullback_inclB {k : ℕ} (b : ComposableArrows (Deg C 0) k) :
    IsPullback (inclB y b) (SSet.stdSimplex.isTerminalObj₀.from _) ((projB C y).app (op ⦋k⦌))
      (SSet.const (vtxB b)) := by
  refine IsPullback.of_right ?_ (by ext; rfl) (isPullback_rowLast y k)
  have e : inclB y b ≫ (overB C y).map (lastV k).op = inclB y (reidx (lastV k) ⋙ b) := by
    ext q f
    refine (toOv_whisker (reidx (lastV k)) _ _).trans (toOv_congr rfl (heq_of_eq ?_))
    change (degCh b q.unop.len).map (𝟙 _) ≫ (f : toDeg q.unop.len (unDeg (b.obj (Fin.last k))) ⟶
      toDeg q.unop.len y) = f
    rw [CategoryTheory.Functor.map_id]
    exact @Category.id_comp (Deg C q.unop.len) _ (toDeg _ (unDeg (b.obj (Fin.last k))))
      (toDeg _ y) f
  rw [e, SSet.const_comp]
  exact isPullback_inclB0 y (reidx (lastV k) ⋙ b)

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
