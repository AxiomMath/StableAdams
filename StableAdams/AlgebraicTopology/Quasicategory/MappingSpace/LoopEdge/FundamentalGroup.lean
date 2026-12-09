module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Components
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgePathPresentation
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left loop components and the realized fundamental group

For a Kan complex `K` with vertex `x`:

* `edgeLoop x s`: the **positive realized edge loop** of a loop vertex `s` of `LMap x x`, the class
  of `t ↦ |s|(1 - t, t)` (`ePath (simplex s) 0 1`) based at the literal realized vertex;
* `piOneMulEquivOp`: `π₁^{simp}(K, x) ≃* (π₁(|K|, x))ᵐᵒᵖ`, the composite of Milnor's unit
  bijection `K → Sing |K|` (a group homomorphism `mapπHom`), the multiplicative last-prism
  singular–cubical comparison `singularCubicalMulEquivOp` and Mathlib's
  `pi1MulEquivFundamentalGroup`;
* **`leftMappingLoopEquiv x : π₀ (LMap x x) ≃* FundamentalGroup |K| (vertex x)`**, with the
  edge-composition group law of `LoopEdge`, and **`leftMappingLoopEquiv_mk`**: the class of a
  loop vertex goes to its positive edge loop (no inversion);
* `exists_edgeLoop_eq`: every element of `π₁(|K|, x)` is the positive edge loop of a loop vertex.
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SingularCube
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

variable {K : SSet.{u}} (x : K _⦋0⦌)

/-! ### Positive edge loops of loop vertices -/

lemma simplex_vtx_loop (s : (Core.LMap x x) _⦋0⦌) (i : Fin 2) :
    simplex s.1 (vtx i) = vertex x := by
  have h := vertex_map s.1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  rw [show (default : stdSimplex ℝ (Fin 1)) = vtx 0 from Subsingleton.elim _ _,
    stdSimplex.map_vertex] at h
  change vertex _ = simplex s.1 (vtx i) at h
  rw [← h]
  congr 1
  fin_cases i
  · exact s.2.1
  · have e : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
      ext j : 3
      fin_cases j
      rfl
    exact (congrArg (fun φ => K.map (Quiver.Hom.op φ) s.1) e).trans
      (s.2.2.trans (const_zero_zero x))

/-- **The positive realized edge loop** of a loop vertex: `t ↦ |s|(1 - t, t)`. -/
def edgeLoop (s : (Core.LMap x x) _⦋0⦌) : FundamentalGroup |K| (vertex x) :=
  .of (pc ((ePath (simplex s.1) 0 1).cast (simplex_vtx_loop x s 0).symm (simplex_vtx_loop x s 1).symm))

/-! ### `π₁^{simp}(K, x) ≃* π₁(|K|, x)ᵐᵒᵖ` -/

variable [KanComplex K]

/-- Milnor's unit `K → Sing |K|` on `π₁`, as a group isomorphism. -/
def unitPiOne : π K 1 x ≃* π (TopCat.toSSet.obj (SSet.toTop.obj K)) 1 (y0 (vertex x)) :=
  MulEquiv.ofBijective (mapπHom (n := 0) (sSetTopAdj.unit.app K) (unit_vertex K x))
    ((PuncturedCellRetraction.bijective_mapπ_iff_of_eq' (sSetTopAdj.unit.app K) rfl (unit_vertex K x)).1
      (KanQuillen.Milnor.bijective_mapπ_unit 1 K x))

/-- **The simplicial-to-realized comparison** `π₁^{simp}(K, x) ≃* (π₁(|K|, x))ᵐᵒᵖ`. -/
def piOneMulEquivOp : π K 1 x ≃* (FundamentalGroup |K| (vertex x))ᵐᵒᵖ :=
  (unitPiOne x).trans (SingularMul.singularCubicalMulEquivOp.trans
    (MulEquiv.op HomotopyGroup.pi1MulEquivFundamentalGroup))

lemma Q_zero (z : stdSimplex ℝ (Fin 1)) (s : I) : SingularMul.Q (m := 0) (z, s) = SingularMul.seg s := by
  have hz : z.1 0 = 1 := by
    have h := z.2.2
    simpa using h
  apply Subtype.ext
  funext k
  fin_cases k
  · change (SingularMul.seg s).1 0 * z.1 (Fin.last 0) = (SingularMul.seg s).1 0
    rw [show (Fin.last 0) = 0 from rfl, hz, mul_one]
  · change (SingularMul.seg s).1 1 * z.1 (Fin.last 0) = (SingularMul.seg s).1 1
    rw [show (Fin.last 0) = 0 from rfl, hz, mul_one]

/-- **Positive edge formula** for `piOneMulEquivOp`. -/
theorem piOneMulEquivOp_toPt (s : (Core.LMap x x) _⦋0⦌) :
    piOneMulEquivOp x (π.mk (toPt x s)) = MulOpposite.op (edgeLoop x s) := by
  change MulOpposite.op (HomotopyGroup.pi1MulEquivFundamentalGroup
    (SingularMul.singularCubicalEquivLast
      (π.mk (push (sSetTopAdj.unit.app K) (unit_vertex K x) (toPt x s))))) = _
  rw [SingularMul.singularCubicalEquivLast_mk]
  congr 1
  change End.of (pc (genLoopEquivOfUnique (Fin 1) (SingularMul.toLoop'
    (push (sSetTopAdj.unit.app K) (unit_vertex K x) (toPt x s))))) = _
  unfold edgeLoop
  congr 2
  ext t
  change sim ((toPt x s).map ≫ sSetTopAdj.unit.app K) (SingularMul.ψ 0 (fun _ => t)) =
    simplex s.1 (segP 0 1 t)
  rw [SingularMul.ψ_apply, Q_zero, ← EdgePathPresentation.EdgePres.segP01]
  unfold sim
  rw [SSet.yonedaEquiv_comp, toPt_map, Equiv.apply_symm_apply]
  rfl

/-! ### `π₀ (LMap x x) ≃* π₁(|K|, x)` -/

/-- **`leftMappingLoopEquiv`**: components of the left loop mapping object, with the
edge-composition group law, are the realized fundamental group. -/
def leftMappingLoopEquiv : (Core.LMap x x).π₀ ≃* FundamentalGroup |K| (vertex x) where
  toFun a := (piOneMulEquivOp x (piZeroMulEquivOp x a).unop).unop
  invFun g := (piZeroMulEquivOp x).symm (MulOpposite.op ((piOneMulEquivOp x).symm (MulOpposite.op g)))
  left_inv a := by simp
  right_inv g := by simp
  map_mul' a b := by
    simp only [map_mul, MulOpposite.unop_mul]

/-- **The positive edge formula**: the class of a loop vertex goes to its positive edge loop. -/
@[simp] theorem leftMappingLoopEquiv_mk (s : (Core.LMap x x) _⦋0⦌) :
    leftMappingLoopEquiv x (π₀.mk s) = edgeLoop x s := by
  change (piOneMulEquivOp x (π.mk (toPt x s))).unop = _
  rw [piOneMulEquivOp_toPt]
  rfl

/-- Every element of `π₁(|K|, x)` is a positive edge loop of a single loop edge. -/
theorem exists_edgeLoop_eq (γ : FundamentalGroup |K| (vertex x)) :
    ∃ s : (Core.LMap x x) _⦋0⦌, edgeLoop x s = γ := by
  obtain ⟨a, rfl⟩ := (leftMappingLoopEquiv x).surjective γ
  induction a using π₀.rec with
  | mk s => exact ⟨s, (leftMappingLoopEquiv_mk x s).symm⟩

end StableAdams.PicardFundamentalGroup
