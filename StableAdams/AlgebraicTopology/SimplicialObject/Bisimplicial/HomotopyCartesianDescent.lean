module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.RowFibrationReplacement
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.Functoriality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SharpDiagonalDescent
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.StdSimplex
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy-cartesian realization descent

Let `p : E ⟶ Y` be a map of bisimplicial sets
(`BisSet = Δᵒᵖ ⥤ SSet`, outer index first, rows `E_q`) all of whose outer naturality squares are
homotopy cartesian (`MappingComplexComponents.OuterHC`, inner Kan–Quillen convention `ProperModelDerivedPullback.sSetFact`). Then:

* `fullChart_hc`: every full outer-chart square `E_q × Δ[q] → diag E` over
  `Y_q × Δ[q] → diag Y` (chart `(x, β) ↦ E(β) x`) is homotopy cartesian (no sharpness on rows);
* `vertex_hc`: for every vertex `v ∈ [q]`, the fixed-vertex square `E_q → diag E` over
  `Y_q → diag Y` (`vertexChart`) is homotopy cartesian;
* `vertexChart_app`: the fixed-vertex map is the actual map `x ↦ E(α_v) x` with
  `α_v : [r] → [q]` constant at `v`.

Proof: strict functorial row replacement `E → E' → Y` (`MappingComplexComponents`), Kan rows are
sharp (`SignedWordHammockDiagram`), sharp diagonal descent (`StrongCotensorPrefixRefinement`) for `E'`, homotopy-cartesian invariance along
`i_q × 1` and `diag i` (`PointedSimplicialSetModel`), then along the vertex inclusions
`E_q → E_q × Δ[q]`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  MorphismProperty HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
  StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.SkelDiag

attribute [local instance] KanQuillen.modelCategory

/-! ### Vertex inclusions `X → X × Δ[n]` -/

section Vertex

variable (X : SSet.{u}) (n : ℕ) (v : Fin (n + 1))

/-- The vertex inclusion `X → X × Δ[n]`, `x ↦ (x, v)`. -/
def vtx : X ⟶ X ⊗ Δ[n] :=
  lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v))

lemma vtx_fst : vtx X n v ≫ fst X Δ[n] = 𝟙 X := lift_fst _ _

lemma vtx_app (r : SimplexCategoryᵒᵖ) (x : X.obj r) :
    (vtx X n v).app r x = (x, SSet.stdSimplex.const n v r) := by
  refine Prod.ext rfl ?_
  apply SSet.stdSimplex.objEquiv.injective
  ext i : 3
  rfl

lemma vtx_naturality {X X' : SSet.{u}} (g : X ⟶ X') :
    g ≫ vtx X' n v = vtx X n v ≫ (g ▷ Δ[n]) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [vtx]

/-- The projection `X × Δ[n] → X` is a weak equivalence. -/
theorem isWeakEquivalence_fst_stdSimplex : SSetW.IsWeakEquivalence (fst X Δ[n]) := by
  have hs : SSetW.IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[n]) :=
    PuncturedCellRetraction.isWeakEquivalence_of_contractible _
  have hiso : IsIso (fst X Δ[0]) :=
    ⟨⟨lift (𝟙 X) (SSet.stdSimplex.isTerminalObj₀.from X), by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, lift_fst _ _⟩⟩
  rw [← whiskerLeft_fst X (SSet.stdSimplex.isTerminalObj₀.{u}.from Δ[n])]
  exact (SSetW.isWeakEquivalence_whiskerLeft hs X).comp (SSetW.isWeakEquivalence_of_isIso _)

/-- The vertex inclusion is a weak equivalence. -/
theorem isWeakEquivalence_vtx : SSetW.IsWeakEquivalence (vtx X n v) := by
  refine SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_fst_stdSimplex X n) ?_
  rw [vtx_fst]
  exact SSetW.isWeakEquivalence_id X

end Vertex

/-! ### The fixed-vertex chart and its identification -/

section Chart

variable (E : BisSet.{u}) (q : ℕ) (v : Fin (q + 1))

/-- The fixed-vertex chart `E_q → diag E`, `x ↦ E(α_v) x`. -/
def vertexChart : E.obj (op ⦋q⦌) ⟶ diag.obj E := vtx _ q v ≫ comp E ⦋q⦌

/-- The fixed-vertex chart in inner degree `r` sends `x ∈ E_{q,r}` to `E(α_v) x ∈ E_{r,r}`, where
`α_v : [r] → [q]` is constant at `v`. -/
lemma vertexChart_app (r : SimplexCategoryᵒᵖ) (x : (E.obj (op ⦋q⦌)).obj r) :
    (vertexChart E q v).app r x =
      (E.map (SimplexCategory.const r.unop ⦋q⦌ v).op).app r x := by
  change (comp E ⦋q⦌).app r ((vtx _ q v).app r x) = _
  rw [vtx_app, comp_app]
  congr 4

variable {E} {Y : BisSet.{u}} (p : E ⟶ Y)

lemma vertexChart_nat :
    p.app (op ⦋q⦌) ≫ vertexChart Y q v = vertexChart E q v ≫ diag.map p := by
  rw [vertexChart, vertexChart, reassoc_of% (vtx_naturality q v (p.app (op ⦋q⦌))),
    StrongCotensorPrefixRefinement.compNat, Category.assoc]

end Chart

/-! ### The full-chart and fixed-vertex squares -/

section Descent

variable {E Y : BisSet.{u}} (p : E ⟶ Y)

/-- **Full-chart descent without sharpness**: if every outer square of `p` is homotopy cartesian,
every full outer-chart square `E_q × Δ[q] → diag E` over `Y_q × Δ[q] → diag Y` is homotopy
cartesian. -/
theorem fullChart_hc (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (j : ℕ) :
    IsHomotopyCartesian sSetFact (comp Y ⦋j⦌) (diag.map p) (p.app (op ⦋j⦌) ▷ Δ[j])
      (comp E ⦋j⦌) (StrongCotensorPrefixRefinement.compNat p ⦋j⦌) := by
  set i := (rowFact p).i
  set p' := (rowFact p).p
  have hp' : ∀ q, IsSharp (p'.app q) := fun q =>
    SignedWordHammockDiagram.Sharp.isSharp_of_kanFibration _ (rowFact_p_kan p q)
  have hsq' : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p' θ := fun _ _ θ =>
    (rowFact_homotopyCartesian p θ).1 (hsq θ)
  have hd := (StrongCotensorPrefixRefinement.bisimplicial_sharp_diagonal_descent p' hp' hsq').2.1 j
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (𝟙 _) (diag.map i) (𝟙 _) (i.app (op ⦋j⦌) ▷ Δ[j]) (by simp) ?_ ?_ ?_
    (SSetW.isWeakEquivalence_id _) (rowFact_diag_weak p) (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_whiskerRight (rowFact_i_weak p _) _)).2 hd
  · rw [Category.comp_id, ← Functor.map_comp, rowFact_fac]
  · rw [Category.comp_id, ← comp_whiskerRight, app_fac]
  · exact (StrongCotensorPrefixRefinement.compNat i ⦋j⦌).symm

/-- **Fixed-vertex descent** (simplicial form): for every `q` and every vertex `v ∈ [q]` the
square `E_q → diag E` over `Y_q → diag Y` given by the fixed-vertex charts is homotopy
cartesian. -/
theorem vertex_hc (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) (q : ℕ)
    (v : Fin (q + 1)) :
    IsHomotopyCartesian sSetFact (vertexChart Y q v) (diag.map p) (p.app (op ⦋q⦌))
      (vertexChart E q v) (vertexChart_nat q v p) := by
  refine (PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (vtx _ q v) (𝟙 _) (𝟙 _) (vtx _ q v) (by rw [Category.comp_id]; rfl)
    (by rw [Category.comp_id, Category.id_comp]) ?_ ?_
    (isWeakEquivalence_vtx _ q v) (SSetW.isWeakEquivalence_id _)
    (SSetW.isWeakEquivalence_id _) (isWeakEquivalence_vtx _ q v)).2 (fullChart_hc p hsq q)
  · exact vtx_naturality q v _
  · rw [Category.comp_id]; rfl

end Descent

end StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion
