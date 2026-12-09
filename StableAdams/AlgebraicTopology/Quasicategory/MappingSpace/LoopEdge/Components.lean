module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import Mathlib.Algebra.Group.TransferInstance
public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the left loop mapping object of a Kan complex

For a Kan complex `K` and a vertex `x`, a vertex of the existing left mapping object
`StableAdams.SectionedFibrationClassification.Core.LMap (X := K) x x` is a literal loop edge at `x` (a `1`-simplex with both
vertices `x`), and an edge of `LMap x x` from `f` to `g` is a `2`-simplex `τ` with `d₀ τ` the
degenerate edge of `x`, `d₂ τ = f`, `d₁ τ = g`.

* `toPt`/`ofPt`: loop vertices of `LMap x x` are exactly the pointed `1`-simplices
  `K.PtSimplex 1 x`;
* `piZeroEquiv : π₀ (LMap x x) ≃ KanCx.π K 1 x` (edges of `LMap` are `RelStruct · · 1`);
* the **edge-composition group law** on `π₀ (LMap x x)`: `[g] * [f]` is the class of the third
  face of a `2`-simplex with `d₂ = f` and `d₀ = g` (first `f`, then `g`; categorical composition
  `g ∘ f`, `mul_of_triangle`); the class of the degenerate loop is `1` (`one_eq`).

**Multiplication convention.** The Riou-port product on `KanCx.π K 1 x` composes in the
opposite (path) order: `a * b` is "first `a`, then `b`". Hence `piZeroMulEquivOp :
π₀ (LMap x x) ≃* (KanCx.π K 1 x)ᵐᵒᵖ` is the exposed comparison; no individual edge is inverted.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet SSet.PtSimplex StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx

variable {K : SSet.{u}} (x : K _⦋0⦌)

lemma const_zero_zero : K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x := by
  have : SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  rw [this, op_id, Functor.map_id_apply]

lemma δ_one_eq_const : (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) =
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
  ext i : 3
  fin_cases i
  rfl

lemma yonedaEquiv_const_zero :
    SSet.yonedaEquiv (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) = x :=
  (Core.yoneda_const x).trans (const_zero_zero x)

/-! ### Loop vertices are pointed `1`-simplices -/

/-- A loop vertex of `LMap x x` as a pointed `1`-simplex. -/
def toPt (σ : (Core.LMap x x) _⦋0⦌) : K.PtSimplex 1 x :=
  Mul.ptMk x (SSet.yonedaEquiv.symm σ.1) (fun j => by
    apply SSet.yonedaEquiv.injective
    rw [← Core.face_of_map, Equiv.apply_symm_apply, yonedaEquiv_const_zero]
    fin_cases j
    · exact σ.2.2.trans (const_zero_zero x)
    · change K.map (SimplexCategory.δ (1 : Fin 2)).op σ.1 = x
      rw [δ_one_eq_const]
      exact σ.2.1)

@[simp] lemma toPt_map (σ : (Core.LMap x x) _⦋0⦌) : (toPt x σ).map = SSet.yonedaEquiv.symm σ.1 := rfl

/-- A pointed `1`-simplex as a loop vertex of `LMap x x`. -/
def ofPt (p : K.PtSimplex 1 x) : (Core.LMap x x) _⦋0⦌ :=
  ⟨SSet.yonedaEquiv p.map, by
    constructor
    · change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SSet.yonedaEquiv p.map) = x
      rw [← δ_one_eq_const]
      change K.δ 1 (SSet.yonedaEquiv p.map) = x
      rw [Core.face_of_map, p.δ_map, yonedaEquiv_const_zero]
    · change K.δ 0 (SSet.yonedaEquiv p.map) = _
      rw [Core.face_of_map, p.δ_map, Core.yoneda_const]⟩

@[simp] lemma ofPt_val (p : K.PtSimplex 1 x) : (ofPt x p).1 = SSet.yonedaEquiv p.map := rfl

@[simp] lemma ofPt_toPt (σ : (Core.LMap x x) _⦋0⦌) : ofPt x (toPt x σ) = σ :=
  Subtype.ext (Equiv.apply_symm_apply _ _)

@[simp] lemma toPt_ofPt (p : K.PtSimplex 1 x) : toPt x (ofPt x p) = p := by
  ext : 1
  exact Equiv.symm_apply_apply _ _

/-! ### Edges of `LMap x x` -/

/-- The `2`-simplex of an edge of `LMap x x`. -/
lemma edge_faces {σ₀ σ₁ : (Core.LMap x x) _⦋0⦌} (e : Edge σ₀ σ₁) :
    K.δ 2 e.edge.1 = σ₀.1 ∧ K.δ 1 e.edge.1 = σ₁.1 ∧
      K.δ 0 e.edge.1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
  refine ⟨?_, ?_, e.edge.2.2⟩
  · exact (Core.LMap_δ_val x x (n := 0) 1 e.edge).symm.trans (congrArg Subtype.val e.src_eq)
  · exact (Core.LMap_δ_val x x (n := 0) 0 e.edge).symm.trans (congrArg Subtype.val e.tgt_eq)

/-- An edge of `LMap x x` from `σ₀` to `σ₁` is a `RelStruct (toPt σ₁) (toPt σ₀) 1`. -/
def relOfEdge {σ₀ σ₁ : (Core.LMap x x) _⦋0⦌} (e : Edge σ₀ σ₁) :
    RelStruct (toPt x σ₁) (toPt x σ₀) 1 where
  map := SSet.yonedaEquiv.symm e.edge.1
  δ_castSucc_map := by
    apply SSet.yonedaEquiv.injective
    rw [← Core.face_of_map, Equiv.apply_symm_apply]
    exact (edge_faces x e).2.1.trans (Equiv.apply_symm_apply _ _).symm
  δ_succ_map := by
    apply SSet.yonedaEquiv.injective
    rw [← Core.face_of_map, Equiv.apply_symm_apply]
    exact (edge_faces x e).1.trans (Equiv.apply_symm_apply _ _).symm
  δ_map_of_lt j hj := by
    obtain rfl : j = 0 := by
      apply Fin.ext
      have : (j : ℕ) < 1 := by simpa [Fin.lt_def] using hj
      simp only [Fin.val_zero]
      omega
    apply SSet.yonedaEquiv.injective
    rw [← Core.face_of_map, Equiv.apply_symm_apply, Core.yoneda_const]
    exact (edge_faces x e).2.2
  δ_map_of_gt j hj := by
    exfalso
    have : (2 : ℕ) < j := hj
    omega

lemma vertex_zero_of_two {τ : K _⦋2⦌} {σ : (Core.LMap x x) _⦋0⦌} (h : K.δ 2 τ = σ.1) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op τ = x := by
  have e : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ 2 := by
    ext i : 3
    fin_cases i
    rfl
  rw [e, op_comp, Functor.map_comp_apply]
  change K.map _ (K.δ 2 τ) = x
  rw [h]
  exact σ.2.1

/-- The `LMap` `1`-simplex of a `RelStruct p q 1`. -/
def edgeSimplex {p q : K.PtSimplex 1 x} (r : RelStruct p q 1) : (Core.LMap x x) _⦋1⦌ :=
  ⟨SSet.yonedaEquiv r.map, by
    refine ⟨?_, ?_⟩
    · refine vertex_zero_of_two x (σ := ofPt x q) ?_
      rw [Core.face_of_map]
      exact congrArg SSet.yonedaEquiv r.δ_succ_map
    · change K.δ 0 (SSet.yonedaEquiv r.map) = _
      rw [Core.face_of_map, r.δ_map_of_lt 0 (by decide), Core.yoneda_const]⟩

lemma edgeSimplex_δ_one {p q : K.PtSimplex 1 x} (r : RelStruct p q 1) :
    (Core.LMap x x).δ 1 (edgeSimplex x r) = ofPt x q := by
  apply Subtype.ext
  refine (Core.LMap_δ_val x x (n := 0) 1 (edgeSimplex x r)).trans ?_
  change K.δ 2 (SSet.yonedaEquiv r.map) = SSet.yonedaEquiv q.map
  rw [Core.face_of_map]
  exact congrArg SSet.yonedaEquiv r.δ_succ_map

lemma edgeSimplex_δ_zero {p q : K.PtSimplex 1 x} (r : RelStruct p q 1) :
    (Core.LMap x x).δ 0 (edgeSimplex x r) = ofPt x p := by
  apply Subtype.ext
  refine (Core.LMap_δ_val x x (n := 0) 0 (edgeSimplex x r)).trans ?_
  change K.δ 1 (SSet.yonedaEquiv r.map) = SSet.yonedaEquiv p.map
  rw [Core.face_of_map]
  exact congrArg SSet.yonedaEquiv r.δ_castSucc_map

/-- A `RelStruct p q 1` is an edge of `LMap x x` from `ofPt q` to `ofPt p`. -/
def edgeOfRel {p q : K.PtSimplex 1 x} (r : RelStruct p q 1) : Edge (ofPt x q) (ofPt x p) :=
  Edge.mk (edgeSimplex x r) (edgeSimplex_δ_one x r) (edgeSimplex_δ_zero x r)

variable [KanComplex K]

/-- Components of `LMap x x` to the simplicial fundamental group. -/
def toPi : (Core.LMap x x).π₀ → π K 1 x :=
  π₀.lift (fun σ => π.mk (toPt x σ)) (fun _ _ e =>
    π.mk_eq_mk_iff.2 ⟨Rel.symm (Rel.toZero (relOfEdge x e))⟩)

@[simp] lemma toPi_mk (σ : (Core.LMap x x) _⦋0⦌) : toPi x (π₀.mk σ) = π.mk (toPt x σ) := rfl

/-- The simplicial fundamental group to components of `LMap x x`. -/
def ofPi : π K 1 x → (Core.LMap x x).π₀ :=
  Quotient.lift (fun p => π₀.mk (ofPt x p)) (fun _ _ ⟨r⟩ =>
    (π₀.sound (edgeOfRel x (Rel.ofZero r 1))).symm)

@[simp] lemma ofPi_mk (p : K.PtSimplex 1 x) : ofPi x (π.mk p) = π₀.mk (ofPt x p) := rfl

/-- **`π₀ (LMap x x) ≃ π₁^{simp}(K, x)`.** -/
def piZeroEquiv : (Core.LMap x x).π₀ ≃ π K 1 x where
  toFun := toPi x
  invFun := ofPi x
  left_inv a := by
    induction a using π₀.rec with
    | mk σ => rw [toPi_mk, ofPi_mk, ofPt_toPt]
  right_inv a := by
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    rw [ofPi_mk, toPi_mk, toPt_ofPt]

@[simp] lemma piZeroEquiv_mk (σ : (Core.LMap x x) _⦋0⦌) :
    piZeroEquiv x (π₀.mk σ) = π.mk (toPt x σ) := rfl

/-! ### The edge-composition group law -/

/-- The equivalence with the opposite of the Riou-port simplicial fundamental group. -/
def piZeroEquivOp : (Core.LMap x x).π₀ ≃ (π K 1 x)ᵐᵒᵖ :=
  (piZeroEquiv x).trans MulOpposite.opEquiv

/-- **The edge-composition group law** on `π₀ (LMap x x)`: `[g] * [f]` is first `f`, then `g`. -/
instance loopGroup : Group (Core.LMap x x).π₀ := (piZeroEquivOp x).group

/-- **The exposed opposite-group comparison** `π₀ (LMap x x) ≃* (π₁^{simp}(K, x))ᵐᵒᵖ`. -/
def piZeroMulEquivOp : (Core.LMap x x).π₀ ≃* (π K 1 x)ᵐᵒᵖ :=
  (piZeroEquivOp x).mulEquiv

@[simp] lemma piZeroMulEquivOp_mk (σ : (Core.LMap x x) _⦋0⦌) :
    piZeroMulEquivOp x (π₀.mk σ) = MulOpposite.op (π.mk (toPt x σ)) := rfl

/-- **Composition triangle.** For a `2`-simplex `τ` with `d₂ τ = f`, `d₀ τ = g`, `d₁ τ = h`
(all loops at `x`), `[g] * [f] = [h]` in `π₀ (LMap x x)`. -/
theorem mul_of_triangle (τ : K _⦋2⦌) (f g h : (Core.LMap x x) _⦋0⦌)
    (h₂ : K.δ 2 τ = f.1) (h₀ : K.δ 0 τ = g.1) (h₁ : K.δ 1 τ = h.1) :
    π₀.mk g * π₀.mk f = π₀.mk h := by
  apply (piZeroMulEquivOp x).injective
  rw [map_mul, piZeroMulEquivOp_mk, piZeroMulEquivOp_mk, piZeroMulEquivOp_mk, ← MulOpposite.op_mul]
  congr 1
  let m : MulStruct (toPt x f) (toPt x g) (toPt x h) 0 :=
    { map := SSet.yonedaEquiv.symm τ
      δ_castSucc_castSucc_map := by
        apply SSet.yonedaEquiv.injective
        rw [← Core.face_of_map, Equiv.apply_symm_apply]
        exact h₀.trans (Equiv.apply_symm_apply _ _).symm
      δ_succ_castSucc_map := by
        apply SSet.yonedaEquiv.injective
        rw [← Core.face_of_map, Equiv.apply_symm_apply]
        exact h₁.trans (Equiv.apply_symm_apply _ _).symm
      δ_succ_succ_map := by
        apply SSet.yonedaEquiv.injective
        rw [← Core.face_of_map, Equiv.apply_symm_apply]
        exact h₂.trans (Equiv.apply_symm_apply _ _).symm
      δ_map_of_lt j hj := absurd hj (Fin.not_lt_zero _)
      δ_map_of_gt j hj := by
        exfalso
        have : (2 : ℕ) < j := hj
        omega }
  exact mulAt_eq_of_mulStruct m

/-- The degenerate loop at `x`. -/
def idLoop : (Core.LMap x x) _⦋0⦌ := ofPt x RelativeMorphism.const

omit [KanComplex K] in
lemma idLoop_val : (idLoop x).1 = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x :=
  Core.yoneda_const x

/-- **Degeneracy identity**: the class of the degenerate loop is `1`. -/
theorem one_eq : π₀.mk (idLoop x) = (1 : (Core.LMap x x).π₀) := by
  apply (piZeroMulEquivOp x).injective
  rw [map_one, piZeroMulEquivOp_mk, idLoop, toPt_ofPt]
  rfl

end StableAdams.PicardFundamentalGroup
