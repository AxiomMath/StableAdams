module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex

@[expose] public section

/-!
# Singular edges of paths and the two triangle constructions

For a space `B`, a continuous map `γ : I → B` gives the singular edge `pathSimplex γ` of
`Sing B`, `(x₀, x₁) ↦ γ x₁`, from `γ 0` to `γ 1`. Two kinds of singular triangles relate
these edges:

* the composition triangle `(x₀, x₁, x₂) ↦ (γ₁ * γ₂)(x₁/2 + x₂)`, with faces `γ₁`, `γ₂` and
  `γ₁ * γ₂` (`compTriangle`);
* for a homotopy `F` rel endpoints from `γ` to `γ'`, the two affine triangles
  `(x₀, x₁, x₂) ↦ F(x₂, x₁ + x₂)` and `F(x₁ + x₂, x₂)`, with faces `γ`, the constant edge and the
  diagonal `t ↦ F(t, t)`, resp. the constant edge, `γ'` and the diagonal (`homotopyTriangle₁`,
  `homotopyTriangle₂`).

The constant path gives the degenerate edge (`pathSimplex_const`).
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open StableAdams.GammaSpaceHomotopyTheory.SingularKan

variable {B : TopCat.{u}}

lemma continuous_coord {n : ℕ} (k : Fin n) : Continuous fun w : stdSimplex ℝ (Fin n) => w k :=
  (continuous_apply k).comp continuous_subtype_val

/-- The coordinate `(x₀, x₁) ↦ x₁` identifying the topological `1`-simplex with `I`. -/
def edgeCoord : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨fun w => ⟨w 1, stdSimplex.zero_le w 1, by
    have := stdSimplex.sum_eq_one w
    rw [Fin.sum_univ_two] at this
    linarith [stdSimplex.zero_le w 0]⟩, (continuous_coord 1).subtype_mk _⟩

@[simp]
lemma coe_edgeCoord (w : stdSimplex ℝ (Fin 2)) : (edgeCoord w : ℝ) = w 1 := rfl

/-- The singular edge `(x₀, x₁) ↦ γ x₁` of a map `γ : I → B`. -/
def pathSimplex (γ : C(I, B)) : (TopCat.toSSet.obj B) _⦋1⦌ :=
  (B.toSSetObjEquivSet (op ⦋1⦌)).symm (γ.comp edgeCoord)

lemma toSSetObjEquiv_pathSimplex (γ : C(I, B)) (w : stdSimplex ℝ (Fin 2)) :
    B.toSSetObjEquivSet (op ⦋1⦌) (pathSimplex γ) w = γ (edgeCoord w) := by
  simp [pathSimplex]

/-- Singular simplices are determined by their underlying maps on the standard simplex. -/
lemma toSSet_ext {n : ℕ} {s τ : (TopCat.toSSet.obj B) _⦋n⦌}
    (h : ∀ z, B.toSSetObjEquivSet (op ⦋n⦌) s z = B.toSSetObjEquivSet (op ⦋n⦌) τ z) : s = τ :=
  (B.toSSetObjEquivSet _).injective (ContinuousMap.ext h)

lemma toSSetObjEquiv_δ {n : ℕ} (s : (TopCat.toSSet.obj B) _⦋n + 1⦌) (i : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    B.toSSetObjEquivSet (op ⦋n⦌) ((TopCat.toSSet.obj B).δ i s) z =
      B.toSSetObjEquivSet (op ⦋n + 1⦌) s (stdSimplex.map i.succAbove z) :=
  TopCat.toSSetObjEquivSet_δ_apply s i z

lemma toSSetObj₀Equiv_eq (v : (TopCat.toSSet.obj B) _⦋0⦌) (z : stdSimplex ℝ (Fin 1)) :
    TopCat.toSSetObj₀Equiv v = B.toSSetObjEquivSet (op ⦋0⦌) v z := by
  exact TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet v z

/-- The vertices of a singular edge. -/
lemma toSSetObj₀Equiv_δ (s : (TopCat.toSSet.obj B) _⦋1⦌) (i : Fin 2) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj B).δ i s) =
      B.toSSetObjEquivSet (op ⦋1⦌) s (stdSimplex.vertex (i.succAbove 0)) := by
  rw [toSSetObj₀Equiv_eq _ (stdSimplex.vertex 0), toSSetObjEquiv_δ, stdSimplex.map_vertex]

lemma δ_one_pathSimplex (γ : C(I, B)) :
    (TopCat.toSSet.obj B).δ 1 (pathSimplex γ) = TopCat.toSSetObj₀Equiv.symm (γ 0) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [toSSetObj₀Equiv_δ, Equiv.apply_symm_apply, toSSetObjEquiv_pathSimplex]
  congr 1

lemma δ_zero_pathSimplex (γ : C(I, B)) :
    (TopCat.toSSet.obj B).δ 0 (pathSimplex γ) = TopCat.toSSetObj₀Equiv.symm (γ 1) := by
  apply TopCat.toSSetObj₀Equiv.injective
  rw [toSSetObj₀Equiv_δ, Equiv.apply_symm_apply, toSSetObjEquiv_pathSimplex]
  congr 1

/-- The constant path gives the degenerate edge at its point. -/
lemma pathSimplex_const (x : B) :
    pathSimplex (ContinuousMap.const I x) =
      (TopCat.toSSet.obj B).σ 0 (TopCat.toSSetObj₀Equiv.symm x) := by
  apply toSSet_ext
  intro z
  rw [toSSetObjEquiv_pathSimplex, TopCat.toSSetObjEquivSet_σ_apply,
    TopCat.toSSetObj₀Equiv_symm_apply_set, Equiv.apply_symm_apply]
  rfl

/-! ### Triangles -/

/-- The singular triangle of a map on the topological `2`-simplex. -/
def triangle (f : C(stdSimplex ℝ (Fin 3), B)) : (TopCat.toSSet.obj B) _⦋2⦌ :=
  (B.toSSetObjEquivSet (op ⦋2⦌)).symm f

/-- A face of a triangle is the edge of a path when the two maps agree on the face. -/
lemma δ_triangle_eq (f : C(stdSimplex ℝ (Fin 3), B)) (i : Fin 3) (γ : C(I, B))
    (h : ∀ z : stdSimplex ℝ (Fin 2), f (stdSimplex.map i.succAbove z) = γ (edgeCoord z)) :
    (TopCat.toSSet.obj B).δ i (triangle f) = pathSimplex γ := by
  apply toSSet_ext
  intro z
  rw [toSSetObjEquiv_δ, toSSetObjEquiv_pathSimplex, ← h]
  simp [triangle]

lemma face_apply (i : Fin 3) (z : stdSimplex ℝ (Fin 2)) (a : Fin 2) :
    stdSimplex.map i.succAbove z (i.succAbove a) = z a :=
  map_apply_succAbove i z a

lemma face_apply_self (i : Fin 3) (z : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map i.succAbove z i = 0 :=
  map_apply_self i z

/-- Coordinates of the faces of the `2`-simplex. -/
lemma face0 (z : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map (0 : Fin 3).succAbove z 0 = 0 ∧ stdSimplex.map (0 : Fin 3).succAbove z 1 = z 0 ∧
      stdSimplex.map (0 : Fin 3).succAbove z 2 = z 1 :=
  ⟨face_apply_self 0 z, face_apply 0 z 0, face_apply 0 z 1⟩

lemma face1 (z : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map (1 : Fin 3).succAbove z 0 = z 0 ∧ stdSimplex.map (1 : Fin 3).succAbove z 1 = 0 ∧
      stdSimplex.map (1 : Fin 3).succAbove z 2 = z 1 :=
  ⟨face_apply 1 z 0, face_apply_self 1 z, face_apply 1 z 1⟩

lemma face2 (z : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map (2 : Fin 3).succAbove z 0 = z 0 ∧ stdSimplex.map (2 : Fin 3).succAbove z 1 = z 1 ∧
      stdSimplex.map (2 : Fin 3).succAbove z 2 = 0 :=
  ⟨face_apply 2 z 0, face_apply 2 z 1, face_apply_self 2 z⟩

lemma sum_two (z : stdSimplex ℝ (Fin 2)) : z 0 + z 1 = 1 := by
  have := stdSimplex.sum_eq_one z
  rwa [Fin.sum_univ_two] at this

lemma sum_three (x : stdSimplex ℝ (Fin 3)) : x 0 + x 1 + x 2 = 1 := by
  have := stdSimplex.sum_eq_one x
  rwa [Fin.sum_univ_three] at this

/-- An element of `I` from a real number known to lie in `[0, 1]`. -/
abbrev toI' (r : ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) : I := ⟨r, h₀, h₁⟩

/-- `x ↦ x₁ + x₂` on the `2`-simplex. -/
def coordSum : C(stdSimplex ℝ (Fin 3), I) :=
  ⟨fun x => toI' (x 1 + x 2) (add_nonneg (stdSimplex.zero_le x 1) (stdSimplex.zero_le x 2))
    (by linarith [sum_three x, stdSimplex.zero_le x 0]),
    ((continuous_coord 1).add (continuous_coord 2)).subtype_mk _⟩

/-- `x ↦ x₂` on the `2`-simplex. -/
def coordTwo : C(stdSimplex ℝ (Fin 3), I) :=
  ⟨fun x => toI' (x 2) (stdSimplex.zero_le x 2)
    (by linarith [sum_three x, stdSimplex.zero_le x 0, stdSimplex.zero_le x 1]),
    (continuous_coord 2).subtype_mk _⟩

/-- `x ↦ x₁ / 2 + x₂` on the `2`-simplex. -/
def coordHalf : C(stdSimplex ℝ (Fin 3), I) :=
  ⟨fun x => toI' (x 1 / 2 + x 2)
    (by linarith [stdSimplex.zero_le x 1, stdSimplex.zero_le x 2])
    (by linarith [sum_three x, stdSimplex.zero_le x 0, stdSimplex.zero_le x 1]),
    (((continuous_coord 1).div_const 2).add (continuous_coord 2)).subtype_mk _⟩

@[simp] lemma coe_coordSum (x) : (coordSum x : ℝ) = x 1 + x 2 := rfl
@[simp] lemma coe_coordTwo (x) : (coordTwo x : ℝ) = x 2 := rfl
@[simp] lemma coe_coordHalf (x) : (coordHalf x : ℝ) = x 1 / 2 + x 2 := rfl

/-- **The composition triangle** `(x₀, x₁, x₂) ↦ (γ₁ * γ₂)(x₁/2 + x₂)`. -/
def compTriangle {x y z : B} (γ₁ : Path x y) (γ₂ : Path y z) : (TopCat.toSSet.obj B) _⦋2⦌ :=
  triangle ((γ₁.trans γ₂).toContinuousMap.comp coordHalf)

lemma δ_two_compTriangle {x y z : B} (γ₁ : Path x y) (γ₂ : Path y z) :
    (TopCat.toSSet.obj B).δ 2 (compTriangle γ₁ γ₂) = pathSimplex γ₁.toContinuousMap := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face2 w
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.trans_apply]
  rw [dite_eq_left_of_eq_true (eq_true (by simp only [coe_coordHalf, h1, h2]; linarith [sum_two w, stdSimplex.zero_le w 0]))]
  congr 1
  ext
  simp only [coe_coordHalf, h1, h2, coe_edgeCoord]
  ring

lemma δ_zero_compTriangle {x y z : B} (γ₁ : Path x y) (γ₂ : Path y z) :
    (TopCat.toSSet.obj B).δ 0 (compTriangle γ₁ γ₂) = pathSimplex γ₂.toContinuousMap := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face0 w
  simp only [ContinuousMap.comp_apply, Path.coe_toContinuousMap, Path.trans_apply]
  have hs := sum_two w
  split_ifs with h
  · have hw1 : w 1 = 0 := by
      simp only [coe_coordHalf, h1, h2] at h
      linarith [stdSimplex.zero_le w 1]
    have e : (edgeCoord w) = 0 := Subtype.ext (by simp [hw1])
    rw [e, Path.source]
    have h2t : (2 * (coordHalf (stdSimplex.map (0 : Fin 3).succAbove w)) : ℝ) = 1 := by
      simp only [coe_coordHalf, h1, h2]; linarith
    exact (congrArg γ₁ (Subtype.ext h2t : _ = (1 : I))).trans γ₁.target
  · congr 1
    ext
    simp only [coe_coordHalf, h1, h2, coe_edgeCoord]
    linarith

lemma δ_one_compTriangle {x y z : B} (γ₁ : Path x y) (γ₂ : Path y z) :
    (TopCat.toSSet.obj B).δ 1 (compTriangle γ₁ γ₂) =
      pathSimplex (γ₁.trans γ₂).toContinuousMap := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face1 w
  simp only [ContinuousMap.comp_apply]
  congr 1
  ext
  simp [h1, h2]

/-! ### The two triangles of a homotopy rel endpoints -/

variable {x y : B} {γ γ' : Path x y}

/-- The diagonal `t ↦ F(t, t)` of a homotopy. -/
def diagonal (F : Path.Homotopy γ γ') : C(I, B) :=
  ⟨fun t => F (t, t), by fun_prop⟩

/-- `(x₀, x₁, x₂) ↦ F(x₂, x₁ + x₂)`: faces `γ`, the constant edge at `y`, the diagonal. -/
def homotopyTriangle₁ (F : Path.Homotopy γ γ') : (TopCat.toSSet.obj B) _⦋2⦌ :=
  triangle ⟨fun w => F (coordTwo w, coordSum w), by fun_prop⟩

/-- `(x₀, x₁, x₂) ↦ F(x₁ + x₂, x₂)`: faces the constant edge at `x`, `γ'`, the diagonal. -/
def homotopyTriangle₂ (F : Path.Homotopy γ γ') : (TopCat.toSSet.obj B) _⦋2⦌ :=
  triangle ⟨fun w => F (coordSum w, coordTwo w), by fun_prop⟩

lemma δ_two_homotopyTriangle₁ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 2 (homotopyTriangle₁ F) = pathSimplex γ.toContinuousMap := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face2 w
  have e₁ : coordTwo (stdSimplex.map (2 : Fin 3).succAbove w) = 0 := Subtype.ext (by simp only [coe_coordTwo, coe_edgeCoord, h2] <;> first | rfl | simp)
  have e₂ : coordSum (stdSimplex.map (2 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordSum, coe_edgeCoord, h1, h2] <;> first | rfl | simp | linarith [sum_two w])
  change F (_, _) = _
  rw [e₁, e₂, ContinuousMap.HomotopyWith.apply_zero]
  try rfl

lemma δ_zero_homotopyTriangle₁ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 0 (homotopyTriangle₁ F) = pathSimplex (ContinuousMap.const I y) := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face0 w
  have e₂ : coordSum (stdSimplex.map (0 : Fin 3).succAbove w) = 1 :=
    Subtype.ext (by simp only [coe_coordSum, h1, h2] <;> first | rfl | simp [sum_two w] | linarith [sum_two w])
  change F (_, _) = _
  rw [e₂, Path.Homotopy.target]
  try rfl

lemma δ_one_homotopyTriangle₁ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 1 (homotopyTriangle₁ F) = pathSimplex (diagonal F) := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face1 w
  have e₁ : coordTwo (stdSimplex.map (1 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordTwo, coe_edgeCoord, h2] <;> first | rfl | simp)
  have e₂ : coordSum (stdSimplex.map (1 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordSum, coe_edgeCoord, h1, h2] <;> first | rfl | simp | linarith [sum_two w])
  change F (_, _) = _
  rw [e₁, e₂]
  try rfl

lemma δ_two_homotopyTriangle₂ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 2 (homotopyTriangle₂ F) = pathSimplex (ContinuousMap.const I x) := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face2 w
  have e₁ : coordTwo (stdSimplex.map (2 : Fin 3).succAbove w) = 0 := Subtype.ext (by simp only [coe_coordTwo, coe_edgeCoord, h2] <;> first | rfl | simp)
  change F (_, _) = _
  rw [e₁, Path.Homotopy.source]
  try rfl

lemma δ_zero_homotopyTriangle₂ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 0 (homotopyTriangle₂ F) = pathSimplex γ'.toContinuousMap := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face0 w
  have e₁ : coordTwo (stdSimplex.map (0 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordTwo, coe_edgeCoord, h2] <;> first | rfl | simp)
  have e₂ : coordSum (stdSimplex.map (0 : Fin 3).succAbove w) = 1 :=
    Subtype.ext (by simp only [coe_coordSum, h1, h2] <;> first | rfl | simp [sum_two w] | linarith [sum_two w])
  change F (_, _) = _
  rw [e₁, e₂, ContinuousMap.HomotopyWith.apply_one]
  try rfl

lemma δ_one_homotopyTriangle₂ (F : Path.Homotopy γ γ') :
    (TopCat.toSSet.obj B).δ 1 (homotopyTriangle₂ F) = pathSimplex (diagonal F) := by
  refine δ_triangle_eq _ _ _ fun w => ?_
  obtain ⟨h0, h1, h2⟩ := face1 w
  have e₁ : coordTwo (stdSimplex.map (1 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordTwo, coe_edgeCoord, h2] <;> first | rfl | simp)
  have e₂ : coordSum (stdSimplex.map (1 : Fin 3).succAbove w) = edgeCoord w :=
    Subtype.ext (by simp only [coe_coordSum, coe_edgeCoord, h1, h2] <;> first | rfl | simp | linarith [sum_two w])
  change F (_, _) = _
  rw [e₁, e₂]
  try rfl

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
