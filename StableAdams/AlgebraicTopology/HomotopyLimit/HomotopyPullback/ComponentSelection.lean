module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Selecting components by a homotopy pullback

For a simplicial set `Y` and a set `U` of components, `Y_U ⊆ Y` consists of the simplices whose vertices
lie in `U` (all vertices of a simplex lie in one component). Its inclusion is a Kan fibration. For Kan
`X, Y, Z`, `h : Z → Y_U ⊆ Y` with `Z → Y_U` weak and any `f : X → Y`, the projection of the path-model
homotopy pullback `X ×_Y Y^I ×_Y Z → X` factors as a trivial Kan fibration onto `X_U = f⁻¹ Y_U`
followed by the inclusion (paths ending in `Y_U` stay in `Y_U`), so its component map is a bijection
onto the components mapping into `U`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CompSel

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory

/-- The `0`-th vertex of a simplex. -/
def v0 {Y : SSet.{u}} {U : SimplexCategoryᵒᵖ} (σ : Y.obj U) : Y _⦋0⦌ :=
  Y.map (SimplexCategory.const ⦋0⦌ U.unop 0).op σ

/-- Simplicial sets in which every vertex is connected to a given one. -/
def Conn (K : SSet.{u}) (k₀ : K _⦋0⦌) : Prop := ∀ k : K _⦋0⦌, π₀.mk k = π₀.mk k₀

lemma const00 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
  ext t : 3
  exact Subsingleton.elim (α := Fin 1) _ _

lemma v0_zero {Y : SSet.{u}} (σ : Y _⦋0⦌) : v0 σ = σ := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op σ = σ
  rw [const00, op_id, Functor.map_id_apply]

lemma v0_map {Y Y' : SSet.{u}} (g : Y ⟶ Y') {U : SimplexCategoryᵒᵖ} (σ : Y.obj U) :
    v0 (g.app U σ) = g.app _ (v0 σ) := (NatTrans.naturality_apply g _ σ).symm

lemma const_comp {n m : ℕ} (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ θ = SimplexCategory.const ⦋0⦌ ⦋m⦌ (θ.toOrderHom 0) := by
  ext t : 3
  rw [Subsingleton.elim t 0]
  rfl

lemma δ1_mkOfLe {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.mkOfLe 0 i (Fin.zero_le i) = SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 := by
  ext t : 3
  rw [Subsingleton.elim t 0]
  rfl

lemma δ0_mkOfLe {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.mkOfLe 0 i (Fin.zero_le i) = SimplexCategory.const ⦋0⦌ ⦋n⦌ i := by
  ext t : 3
  rw [Subsingleton.elim t 0]
  rfl

/-- **Every vertex of a simplex is in the component of its `0`-th vertex.** -/
lemma comp_vertex {Y : SSet.{u}} {n : ℕ} (σ : Y _⦋n⦌) (i : Fin (n + 1)) :
    π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ) = π₀.mk (v0 σ) := by
  symm
  apply π₀.sound
  refine Edge.mk (Y.map (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)).op σ) ?_ ?_
  · change Y.map (SimplexCategory.δ (1 : Fin 2)).op (Y.map _ σ) = _
    rw [← Functor.map_comp_apply, ← op_comp, δ1_mkOfLe]
    rfl
  · change Y.map (SimplexCategory.δ (0 : Fin 2)).op (Y.map _ σ) = _
    rw [← Functor.map_comp_apply, ← op_comp, δ0_mkOfLe]

/-- **All vertices of a simplex lie in one component.** -/
lemma comp_v0_map {Y : SSet.{u}} {n : ℕ} {V : SimplexCategoryᵒᵖ} (θ : op ⦋n⦌ ⟶ V) (σ : Y _⦋n⦌) :
    π₀.mk (v0 (Y.map θ σ)) = π₀.mk (v0 σ) := by
  obtain ⟨⟨m⟩⟩ := V
  change π₀.mk (Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op (Y.map θ σ)) = _
  rw [← Functor.map_comp_apply]
  have : θ ≫ (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op = (SimplexCategory.const ⦋0⦌ ⦋n⦌ (θ.unop.toOrderHom 0)).op :=
    Quiver.Hom.unop_inj (const_comp θ.unop)
  rw [this]
  exact comp_vertex σ _

lemma comp_v0_map' {Y : SSet.{u}} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (σ : Y.obj U) :
    π₀.mk (v0 (Y.map θ σ)) = π₀.mk (v0 σ) := by
  obtain ⟨⟨n⟩⟩ := U
  exact comp_v0_map θ σ

variable {Y : SSet.{u}} (U : Set (π₀ Y))

/-- **The union of components `Y_U`.** -/
def compSub : Y.Subcomplex where
  obj W := {σ | π₀.mk (v0 σ) ∈ U}
  map θ σ hσ := by
    change π₀.mk (v0 (Y.map θ σ)) ∈ U
    rw [comp_v0_map']
    exact hσ

lemma mem_compSub {W : SimplexCategoryᵒᵖ} (σ : Y.obj W) : σ ∈ (compSub U).obj W ↔ π₀.mk (v0 σ) ∈ U := Iff.rfl

/-- A map from a simplicial set whose vertices are all connected to one landing in `Y_U` lands in `Y_U`. -/
lemma factor_of_conn {K : SSet.{u}} (g : K ⟶ Y) (k₀ : K _⦋0⦌) (hK : Conn K k₀)
    (hk : π₀.mk (g.app _ k₀) ∈ U) {W : SimplexCategoryᵒᵖ} (s : K.obj W) : g.app W s ∈ (compSub U).obj W := by
  change π₀.mk (v0 (g.app W s)) ∈ U
  rw [v0_map, ← mapπ₀_mk, hK, mapπ₀_mk]
  exact hk

/-- The vertex `i` of `Δ[n]`. -/
def vtx (n : ℕ) (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)

lemma vtx_eq (n : ℕ) (a : (Δ[n] : SSet.{u}) _⦋0⦌) : a = vtx n ((stdSimplex.objEquiv a).toOrderHom 0) := by
  apply stdSimplex.objEquiv.injective
  rw [vtx, Equiv.apply_symm_apply]
  ext t : 3
  rw [Subsingleton.elim t 0]
  rfl

/-- **`Δ[n]` is connected.** -/
lemma conn_std' (n : ℕ) : Conn (Δ[n] : SSet.{u}) (vtx n 0) := by
  intro a
  rw [vtx_eq n a]
  have := comp_vertex (Y := (Δ[n] : SSet.{u})) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) ((stdSimplex.objEquiv a).toOrderHom 0)
  exact this.trans (congrArg π₀.mk (by
    apply stdSimplex.objEquiv.injective
    ext t : 3
    rw [Subsingleton.elim t 0]
    rfl))

variable {U}

/-- **The inclusion of a union of components is a Kan fibration.** -/
theorem compSub_fibration : Fibration (compSub U).ι := by
  rw [fibration_iff_horns]
  intro n k
  constructor
  intro t b sq
  have hk : vtx (n + 1) k ∈ (horn (n + 1) k).obj (op ⦋0⦌) := by
    rw [mem_horn_iff_notMem_range]
    by_cases hk0 : k = 0
    · refine ⟨1, by rw [hk0]; exact Fin.ne_of_gt (by simp), ?_⟩
      rintro ⟨t', ht⟩
      have : k = 1 := ht
      rw [hk0] at this
      exact absurd this (Fin.ne_of_lt (by simp))
    · refine ⟨0, Ne.symm hk0, ?_⟩
      rintro ⟨t', ht⟩
      exact hk0 ht
  let kv : ((horn (n + 1) k : (Δ[n + 1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋0⦌ := ⟨vtx (n + 1) k, hk⟩
  have hmem : π₀.mk (b.app _ (vtx (n + 1) k)) ∈ U := by
    have e := congrArg (fun F => F.app _ kv) sq.w
    change ((t.app _ kv).1 : Y _⦋0⦌) = b.app _ (vtx (n + 1) k) at e
    rw [← e, ← v0_zero ((t.app _ kv).1 : Y _⦋0⦌)]
    exact (mem_compSub U _).1 (t.app _ kv).2
  have hfac : ∀ {W : SimplexCategoryᵒᵖ} (s : (Δ[n + 1] : SSet.{u}).obj W), b.app W s ∈ (compSub U).obj W :=
    fun s => factor_of_conn U b _ (fun k' => (conn_std' (n + 1) k').trans (conn_std' (n + 1) _).symm) hmem s
  let L : (Δ[n + 1] : SSet.{u}) ⟶ (compSub U : SSet.{u}) := Subcomplex.lift b (by
    rintro W _ ⟨s, rfl⟩; exact hfac s)
  refine ⟨⟨{ l := L, fac_left := ?_, fac_right := rfl }⟩⟩
  rw [← cancel_mono (compSub U).ι, Category.assoc]
  exact sq.w.symm

/-! ### Paths ending in a union of components -/

section Paths

variable (U) {Z : SSet.{u}} (h' : Z ⟶ (compSub U : SSet.{u}))

/-- `h = h' ≫ ι`. -/
abbrev hh : Z ⟶ Y := h' ≫ (compSub U).ι

end Paths

/-! ### The component selection -/

section Select

variable {X Z : SSet.{u}} (f : X ⟶ Y) (U) (h' : Z ⟶ (compSub U : SSet.{u}))

/-- `X_U = f⁻¹(Y_U)`, the components of `X` mapping into `U`. -/
abbrev XU : X.Subcomplex := compSub (mapπ₀ f ⁻¹' U)

end Select

/-! ### Components -/

section Comp

lemma v0_edge {K : SSet.{u}} (e : K _⦋1⦌) : v0 e = K.δ 1 e := by
  change K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = K.map (SimplexCategory.δ (1 : Fin 2)).op e
  rw [show SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) from by
    ext t : 3; rw [Subsingleton.elim t 0]; rfl]

/-- **Components of a union of components inject.** -/
theorem compSub_π₀_injective (V : Set (π₀ Y)) : Function.Injective (mapπ₀ (compSub V).ι) := by
  intro c d hcd
  induction c with | mk a => ?_
  induction d with | mk b => ?_
  rw [mapπ₀_mk, mapπ₀_mk, π₀.mk_eq_mk_iff] at hcd
  have key : ∀ x y : Y _⦋0⦌, Relation.EqvGen π₀Rel x y → ∀ (hx : x ∈ (compSub V).obj (op ⦋0⦌))
      (hy : y ∈ (compSub V).obj (op ⦋0⦌)),
      π₀.mk (X := (compSub V : SSet.{u})) (⟨x, hx⟩ : (compSub V : SSet.{u}) _⦋0⦌) =
        π₀.mk (⟨y, hy⟩ : (compSub V : SSet.{u}) _⦋0⦌) := by
    intro x y hxy
    induction hxy with
    | rel x y hr =>
      obtain ⟨e⟩ := hr
      intro hx hy
      have he : e.edge ∈ (compSub V).obj (op ⦋1⦌) := by
        change π₀.mk (v0 e.edge) ∈ V
        rw [v0_edge, e.src_eq, ← v0_zero x]
        exact hx
      apply π₀.sound
      exact Edge.mk (⟨e.edge, he⟩ : (compSub V : SSet.{u}) _⦋1⦌) (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
    | refl x => intro _ _; rfl
    | symm x y _ ih => intro hx hy; exact (ih hy hx).symm
    | trans x y z hxy _ ih1 ih2 =>
      intro hx hz
      have hy : y ∈ (compSub V).obj (op ⦋0⦌) := by
        change π₀.mk (v0 y) ∈ V
        rw [v0_zero, ← (π₀.mk_eq_mk_iff x y).2 hxy, ← v0_zero x]
        exact hx
      exact (ih1 hx hy).trans (ih2 hy hz)
  exact key a.1 b.1 hcd a.2 b.2

end Comp

end CompSel

end StableAdams.SectionedFibrationClassification
