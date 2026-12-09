module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Components
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher homotopy of the left loop mapping object

For a Kan complex `K` with vertex `x`, the `m`-simplices of `Core.LMap x x` are the `(m+1)`-simplices of `K` with
vertex `0` at `x` and `0`-face constant at `x`; face `j` of `LMap` is face `j + 1` of `K` (`Core.LMap_δ_val`).

* `up` / `down`: maps `Δ[m] ⟶ LMap x x` versus maps `Δ[m+1] ⟶ K` with these two conditions;
* `up_δ_succ`, `up_δ_zero`, `up_const`: the face dictionary.

This file builds the dictionary; the `π_{n+1}(LMap x x) ≃ π_{n+2}(K, x)` equivalence is assembled on top of it.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup.Higher

open SSet SSet.PtSimplex StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx

variable {K : SSet.{u}} (x : K _⦋0⦌)

/-- A map into `LMap x x` as a map into `K` one dimension up. -/
def up {m : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x) : (Δ[m + 1] : SSet.{u}) ⟶ K :=
  SSet.yonedaEquiv.symm (SSet.yonedaEquiv f).1

lemma yonedaEquiv_up {m : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x) :
    SSet.yonedaEquiv (up x f) = (SSet.yonedaEquiv f).1 := Equiv.apply_symm_apply _ _

/-- Face `j + 1` of `up f` is `up` of face `j`. -/
lemma up_δ_succ {m : ℕ} (f : (Δ[m + 1] : SSet.{u}) ⟶ Core.LMap x x) (j : Fin (m + 2)) :
    SSet.stdSimplex.δ j.succ ≫ up x f = up x (SSet.stdSimplex.δ j ≫ f) := by
  apply SSet.yonedaEquiv.injective
  rw [← Core.face_of_map, yonedaEquiv_up, yonedaEquiv_up, ← Core.LMap_δ_val]
  congr 1
  exact Core.face_of_map (X := Core.LMap x x) j f

/-- Face `0` of `up f` is constant at `x`. -/
lemma up_δ_zero {m : ℕ} (f : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x) :
    SSet.stdSimplex.δ 0 ≫ up x f = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [← Core.face_of_map, yonedaEquiv_up, Core.yoneda_const]
  exact (SSet.yonedaEquiv f).2.2


lemma up_injective {m : ℕ} : Function.Injective (up x (m := m)) := by
  intro f g h
  apply SSet.yonedaEquiv.injective
  apply Subtype.ext
  rw [← yonedaEquiv_up, ← yonedaEquiv_up, h]

/-- The identity loop: the base vertex of `LMap x x`. -/
abbrev e : (Core.LMap x x) _⦋0⦌ := ofPt x (RelativeMorphism.const : K.PtSimplex 1 x)

lemma map_to_zero_comp {a b : ℕ} (g : ⦋a⦌ ⟶ ⦋b⦌) (c : ⦋b⦌ ⟶ ⦋0⦌) (d : ⦋a⦌ ⟶ ⦋0⦌) :
    g ≫ c = d := by
  ext i : 3
  exact Subsingleton.elim (α := Fin 1) _ _

/-- `up` of the constant map at the identity loop is constant at `x`. -/
lemma up_const {m : ℕ} : up x (SSet.const (e x) : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x) = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_up, Core.yoneda_const, Core.yoneda_const]
  change K.map (Core.ext0 (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).op
      (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) = _
  rw [← Functor.map_comp_apply, ← op_comp, map_to_zero_comp]

/-- The `LMap` simplex of a map into `K` with vertex `0` at `x` and `0`-face constant. -/
def downSimplex {m : ℕ} (g : (Δ[m + 1] : SSet.{u}) ⟶ K)
    (h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (SSet.yonedaEquiv g) = x)
    (hδ : SSet.stdSimplex.δ 0 ≫ g = SSet.const x) : (Core.LMap x x) _⦋m⦌ :=
  ⟨SSet.yonedaEquiv g, h0, by
    have := congrArg SSet.yonedaEquiv hδ
    rw [← Core.face_of_map, Core.yoneda_const] at this
    exact this⟩

lemma downSimplex_val {m : ℕ} (g : (Δ[m + 1] : SSet.{u}) ⟶ K) h0 hδ :
    (downSimplex x g h0 hδ).1 = SSet.yonedaEquiv g := rfl

/-- The corresponding map into `LMap x x`. -/
def down {m : ℕ} (g : (Δ[m + 1] : SSet.{u}) ⟶ K)
    (h0 : K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op (SSet.yonedaEquiv g) = x)
    (hδ : SSet.stdSimplex.δ 0 ≫ g = SSet.const x) : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x :=
  SSet.yonedaEquiv.symm (downSimplex x g h0 hδ)

lemma up_down {m : ℕ} (g : (Δ[m + 1] : SSet.{u}) ⟶ K) h0 hδ : up x (down x g h0 hδ) = g := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_up, down, Equiv.apply_symm_apply, downSimplex_val]

/-- Vertex `0` of a map whose last face is constant at `x`. -/
lemma vertex_zero_of_last {m : ℕ} (g : (Δ[m + 2] : SSet.{u}) ⟶ K)
    (h : SSet.stdSimplex.δ (Fin.last (m + 2)) ≫ g = SSet.const x) :
    K.map (SimplexCategory.const ⦋0⦌ ⦋m + 2⦌ 0).op (SSet.yonedaEquiv g) = x := by
  have e1 : SimplexCategory.const ⦋0⦌ ⦋m + 2⦌ 0 =
      SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 ≫ SimplexCategory.δ (Fin.last (m + 2)) := by
    ext i : 3
    fin_cases i
    rfl
  rw [e1, op_comp, Functor.map_comp_apply]
  change K.map _ (K.δ (Fin.last (m + 2)) (SSet.yonedaEquiv g)) = x
  rw [Core.face_of_map, h, Core.yoneda_const, ← Functor.map_comp_apply, ← op_comp,
    map_to_zero_comp (d := 𝟙 ⦋0⦌), op_id, Functor.map_id_apply]

/-! ### Pointed simplices -/

variable (n : ℕ)

/-- A pointed `(n+1)`-simplex of `LMap x x` at the identity loop as a pointed `(n+2)`-simplex of `K`. -/
def toPtK (p : (Core.LMap x x).PtSimplex (n + 1) (e x)) : K.PtSimplex (n + 2) x :=
  Mul.ptMk x (up x p.map) fun j => by
    induction j using Fin.cases with
    | zero => exact up_δ_zero x p.map
    | succ i => rw [up_δ_succ, p.δ_map, up_const]

/-- A pointed `(n+2)`-simplex of `K` as a pointed `(n+1)`-simplex of `LMap x x`. -/
def ofPtK (q : K.PtSimplex (n + 2) x) : (Core.LMap x x).PtSimplex (n + 1) (e x) :=
  Mul.ptMk (e x) (down x q.map (vertex_zero_of_last x q.map (q.δ_map _)) (q.δ_map 0)) fun j => by
    apply up_injective x
    rw [← up_δ_succ, up_down, q.δ_map, up_const]

@[simp] lemma toPtK_map (p : (Core.LMap x x).PtSimplex (n + 1) (e x)) : (toPtK x n p).map = up x p.map := rfl

lemma toPtK_ofPtK (q : K.PtSimplex (n + 2) x) : toPtK x n (ofPtK x n q) = q := by
  ext : 1
  exact up_down x q.map (vertex_zero_of_last x q.map (q.δ_map _)) (q.δ_map 0)

lemma ofPtK_toPtK (p : (Core.LMap x x).PtSimplex (n + 1) (e x)) : ofPtK x n (toPtK x n p) = p := by
  ext : 1
  apply up_injective x
  exact up_down x (up x p.map) (vertex_zero_of_last x (up x p.map) ((toPtK x n p).δ_map _))
    ((toPtK x n p).δ_map 0)

/-! ### Homotopies -/

/-- An `LMap` homotopy at index `0` is a `K` homotopy at index `1`. -/
def relUp {p q : (Core.LMap x x).PtSimplex (n + 1) (e x)} (r : RelStruct p q 0) :
    RelStruct (toPtK x n p) (toPtK x n q) 1 where
  map := up x r.map
  δ_castSucc_map := by
    change SSet.stdSimplex.δ (Fin.succ (0 : Fin (n + 3))) ≫ up x r.map = up x p.map
    rw [up_δ_succ]
    exact congrArg (up x) r.δ_castSucc_map
  δ_succ_map := by
    change SSet.stdSimplex.δ (Fin.succ (1 : Fin (n + 3))) ≫ up x r.map = up x q.map
    rw [up_δ_succ]
    exact congrArg (up x) r.δ_succ_map
  δ_map_of_lt j hj := by
    obtain rfl : j = 0 := by
      simp only [Fin.lt_def, Fin.val_castSucc] at hj
      exact Fin.ext (by simp at hj ⊢; omega)
    exact up_δ_zero x r.map
  δ_map_of_gt j hj := by
    induction j using Fin.cases with
    | zero => exact absurd hj (Fin.not_lt_zero _)
    | succ k =>
      rw [up_δ_succ, r.δ_map_of_gt k (by
        have : (2 : ℕ) < (k : ℕ) + 1 := hj
        change (1 : ℕ) < (k : ℕ)
        omega), up_const]

/-- A `K` homotopy at index `1` is an `LMap` homotopy at index `0`. -/
def relDown {p q : (Core.LMap x x).PtSimplex (n + 1) (e x)}
    (R : RelStruct (toPtK x n p) (toPtK x n q) 1) : RelStruct p q 0 where
  map := down x R.map
    (vertex_zero_of_last x R.map (R.δ_map_of_gt _ (by
      change (2 : ℕ) < n + 3
      omega)))
    (R.δ_map_of_lt 0 (by rw [Fin.lt_def]; simp))
  δ_castSucc_map := by
    apply up_injective x
    rw [← up_δ_succ, up_down]
    exact R.δ_castSucc_map
  δ_succ_map := by
    apply up_injective x
    rw [← up_δ_succ, up_down]
    exact R.δ_succ_map
  δ_map_of_lt j hj := absurd hj (Fin.not_lt_zero _)
  δ_map_of_gt j hj := by
    apply up_injective x
    rw [← up_δ_succ, up_down, up_const]
    exact R.δ_map_of_gt j.succ (by
      have : (1 : ℕ) < j := hj
      change (2 : ℕ) < (j : ℕ) + 1
      omega)

variable [KanComplex K]

instance lmapKan : KanComplex (Core.LMap x x) := Core.LMap_kanComplex x x

/-- **`π_{n+1}(LMap x x, id) ≃ π_{n+2}(K, x)`.** -/
def lmapHigherPiEquiv : π (Core.LMap x x) (n + 1) (e x) ≃ π K (n + 2) x where
  toFun := Quotient.lift (fun p => π.mk (toPtK x n p)) (fun _ _ ⟨r⟩ =>
    π.mk_eq_mk_iff.2 ⟨Rel.toZero (relUp x n r)⟩)
  invFun := Quotient.lift (fun q => π.mk (ofPtK x n q)) (fun q q' ⟨r⟩ => by
    apply π.mk_eq_mk_iff.2
    refine ⟨relDown x n ?_⟩
    rw [toPtK_ofPtK, toPtK_ofPtK]
    exact Rel.ofZero r 1)
  left_inv a := by
    induction a using Quotient.inductionOn with
    | h p => exact congrArg π.mk (ofPtK_toPtK x n p)
  right_inv a := by
    induction a using Quotient.inductionOn with
    | h q => exact congrArg π.mk (toPtK_ofPtK x n q)

@[simp] lemma lmapHigherPiEquiv_mk (p : (Core.LMap x x).PtSimplex (n + 1) (e x)) :
    lmapHigherPiEquiv x n (π.mk p) = π.mk (toPtK x n p) := rfl

/-! ### The group law -/

omit [KanComplex K] in
/-- A product witness in `LMap x x` in direction `i` is a product witness in `K` in direction `i.succ`. -/
def mulUp {p q r : (Core.LMap x x).PtSimplex (n + 1) (e x)} {i : Fin (n + 1)} (m : MulStruct p q r i) :
    MulStruct (toPtK x n p) (toPtK x n q) (toPtK x n r) i.succ where
  map := up x m.map
  δ_castSucc_castSucc_map := by
    change SSet.stdSimplex.δ (i.castSucc.castSucc).succ ≫ up x m.map = up x q.map
    rw [up_δ_succ]
    exact congrArg (up x) m.δ_castSucc_castSucc_map
  δ_succ_castSucc_map := by
    change SSet.stdSimplex.δ (i.castSucc.succ).succ ≫ up x m.map = up x r.map
    rw [up_δ_succ]
    exact congrArg (up x) m.δ_succ_castSucc_map
  δ_succ_succ_map := by
    change SSet.stdSimplex.δ (i.succ.succ).succ ≫ up x m.map = up x p.map
    rw [up_δ_succ]
    exact congrArg (up x) m.δ_succ_succ_map
  δ_map_of_lt j hj := by
    induction j using Fin.cases with
    | zero => exact up_δ_zero x m.map
    | succ k =>
      rw [up_δ_succ, m.δ_map_of_lt k (by
        rw [Fin.lt_def] at hj ⊢
        simpa using hj), up_const]
  δ_map_of_gt j hj := by
    induction j using Fin.cases with
    | zero => exact absurd hj (Fin.not_lt_zero _)
    | succ k =>
      rw [up_δ_succ, m.δ_map_of_gt k (by
        rw [Fin.lt_def] at hj ⊢
        simpa using hj), up_const]

/-- **`π_{n+1}(LMap x x, id) ≃* π_{n+2}(K, x)`** as groups. -/
def lmapHigherPiMulEquiv : π (Core.LMap x x) (n + 1) (e x) ≃* π K (n + 2) x :=
  { lmapHigherPiEquiv x n with
    map_mul' := fun a b => by
      induction a using Quotient.inductionOn with
      | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        change lmapHigherPiEquiv x n (mulAt (Fin.last n) (π.mk p) (π.mk q)) =
          mulAt (Fin.last (n + 1)) (lmapHigherPiEquiv x n (π.mk p)) (lmapHigherPiEquiv x n (π.mk q))
        rw [mulAt_eq_of_mulStruct (mulStruct p q (Fin.last n)), lmapHigherPiEquiv_mk,
          lmapHigherPiEquiv_mk, lmapHigherPiEquiv_mk, ← Fin.succ_last]
        exact (mulAt_eq_of_mulStruct (mulUp x n (mulStruct p q (Fin.last n)))).symm }

/-! ### Naturality along maps of Kan complexes -/

section Natural

variable {K' : SSet.{u}} (f : K ⟶ K')

omit [KanComplex K] in
/-- The left loop mapping object is functorial: `σ ↦ f(σ)` in every degree. -/
def lmapMap : Core.LMap x x ⟶ Core.LMap (f.app _ x) (f.app _ x) where
  app U := ↾fun σ => ⟨f.app _ σ.1, by
    refine ⟨?_, ?_⟩
    · rw [← NatTrans.naturality_apply]
      exact congrArg (f.app _) σ.2.1
    · rw [← NatTrans.naturality_apply, σ.2.2, NatTrans.naturality_apply]⟩
  naturality U V θ := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply f (Core.ext0 θ.unop).op σ.1

omit [KanComplex K] in
lemma lmapMap_val {m : ℕ} (σ : (Core.LMap x x) _⦋m⦌) :
    ((lmapMap x f).app _ σ).1 = f.app _ σ.1 := rfl

omit [KanComplex K] in
lemma lmapMap_e : (lmapMap x f).app _ (e x) = e (f.app _ x) := by
  apply Subtype.ext
  change f.app _ (K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x) =
    K'.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (f.app _ x)
  exact NatTrans.naturality_apply f _ x

omit [KanComplex K] in
lemma up_lmapMap {m : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Core.LMap x x) :
    up (f.app _ x) (g ≫ lmapMap x f) = up x g ≫ f := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_up, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, yonedaEquiv_up]
  rfl

variable [KanComplex K']

/-- **Naturality**: transporting along `f` commutes with `π_{n+1}(LMap) ≃* π_{n+2}(K)`. -/
theorem lmapHigherPiMulEquiv_natural (a : π (Core.LMap x x) (n + 1) (e x)) :
    lmapHigherPiMulEquiv (f.app _ x) n (mapπ (lmapMap x f) (lmapMap_e x f) a) =
      mapπ f rfl (lmapHigherPiMulEquiv x n a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    change π.mk (toPtK (f.app _ x) n (push (lmapMap x f) (lmapMap_e x f) p)) =
      π.mk (push f rfl (toPtK x n p))
    congr 1
    ext : 1
    exact up_lmapMap x f p.map

end Natural

end StableAdams.PicardFundamentalGroup.Higher
