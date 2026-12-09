module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical cores and left mapping objects

For a quasicategory `X`:

* `X^≃ ⊆ X` (`core X`): the simplices all of whose edges are invertible in `h₂X` (an edge condition);
  maps of quasicategories preserve cores (`coreMap`);
* `𝓕(A, X) = (X^A)^≃` (`FCore A X`);
* the left mapping object `M^L_X(x, z)` (`LMap x z`): `q`-simplices are `Δ[q+1] → X` with first
  vertex `x` and final `q`-face constant at `z`; operators fix the first vertex and act on the final
  block (`ext0`).

For a quasicategory `S` and `W = 𝓕(E, S)`, `Wpath E S` is the path object `W^{Δ[1]}`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace Core

open SSet FunComplex QCat

/-! ### The core -/

section Core

variable (X : SSet.{u}) [X.Quasicategory]

/-- **The core** `X^≃`: simplices whose every edge is an equivalence edge. -/
def core : X.Subcomplex where
  obj U := {σ | ∀ α : ⦋1⦌ ⟶ U.unop, IsEquivEdge (SSet.Edge.mk' (X.map α.op σ))}
  map {U V} θ σ hσ α := by
    rw [← Functor.map_comp_apply]
    exact hσ (α ≫ θ.unop)

variable {X}

lemma mem_core_iff {U : SimplexCategoryᵒᵖ} (σ : X.obj U) :
    σ ∈ (core X).obj U ↔ ∀ α : ⦋1⦌ ⟶ U.unop, IsEquivEdge (SSet.Edge.mk' (X.map α.op σ)) := Iff.rfl

/-- Identity edges are equivalences. -/
lemma isEquivEdge_id (x : X _⦋0⦌) : IsEquivEdge (SSet.Edge.id x) := by
  change IsIso (cls (SSet.Edge.id x))
  rw [cls]
  erw [Truncated.HomotopyCategory₂.homMk_id]
  infer_instance

/-- Every vertex lies in the core. -/
lemma vertex_mem_core (x : X _⦋0⦌) : x ∈ (core X).obj (op ⦋0⦌) := by
  intro α
  have hα : α = SimplexCategory.σ 0 := by
    ext i : 3
    exact Subsingleton.elim (α := Fin 1) _ _
  subst hα
  exact (isEquivEdge_congr (SSet.Edge.id x) (SSet.Edge.mk' (X.map (SimplexCategory.σ 0).op x)) rfl).1
    (isEquivEdge_id x)

variable {Y : SSet.{u}} [Y.Quasicategory] (φ : X ⟶ Y)

/-- **Cores are natural**: maps of quasicategories preserve cores. -/
def coreMap : (core X : SSet.{u}) ⟶ (core Y : SSet.{u}) :=
  Subcomplex.lift ((core X).ι ≫ φ) (by
    rintro U _ ⟨σ, rfl⟩ α
    change IsEquivEdge (SSet.Edge.mk' (Y.map α.op (φ.app _ σ.1)))
    rw [← NatTrans.naturality_apply]
    exact (isEquivEdge_congr ((SSet.Edge.mk' (X.map α.op σ.1)).map φ)
      (SSet.Edge.mk' (φ.app _ (X.map α.op σ.1))) rfl).1 (isEquivEdge_map φ (σ.2 α)))

@[reassoc (attr := simp)]
lemma coreMap_ι : coreMap φ ≫ (core Y).ι = (core X).ι ≫ φ := rfl

end Core

/-- **`𝓕(A, X) = (X^A)^≃`.** -/
abbrev FCore (A X : SSet.{u}) [X.Quasicategory] : SSet.{u} := (core (Fun A X) : SSet.{u})

/-! ### Left mapping objects -/

section LMap

/-- The extension `[m+1] → [n+1]`, `0 ↦ 0`, `k+1 ↦ θ(k)+1`. -/
def ext0 {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨Fin.cases 0 (fun k => (θ.toOrderHom k).succ), by
    intro i j h
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (by simp [Fin.le_def])
      | succ j =>
        simp only [Fin.cases_succ, Fin.succ_le_succ_iff]
        exact θ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 h)⟩

lemma ext0_zero {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : (ext0 θ).toOrderHom 0 = 0 := rfl

lemma ext0_succ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m + 1)) : (ext0 θ).toOrderHom k.succ = (θ.toOrderHom k).succ := rfl

lemma ext0_id (n : ℕ) : ext0 (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext k : 3
  induction k using Fin.cases <;> rfl

lemma ext0_comp {l m n : ℕ} (θ : ⦋l⦌ ⟶ ⦋m⦌) (θ' : ⦋m⦌ ⟶ ⦋n⦌) : ext0 (θ ≫ θ') = ext0 θ ≫ ext0 θ' := by
  ext k : 3
  induction k using Fin.cases <;> rfl

lemma const_ext0 {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0 ≫ ext0 θ = SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0 := by
  ext k : 3; rfl

lemma δ0_ext0 {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) : SimplexCategory.δ 0 ≫ ext0 θ = θ ≫ SimplexCategory.δ 0 := by
  ext k : 3
  rfl

variable {X : SSet.{u}} (x z : X _⦋0⦌)

/-- **The left mapping object** `M^L_X(x, z)`. -/
def LMap : SSet.{u} where
  obj U := {σ : X _⦋U.unop.len + 1⦌ // X.map (SimplexCategory.const ⦋0⦌ _ 0).op σ = x ∧
    X.map (SimplexCategory.δ (0 : Fin (U.unop.len + 2))).op σ = X.map (SimplexCategory.const ⦋U.unop.len⦌ ⦋0⦌ 0).op z}
  map {U V} θ := ↾fun σ => ⟨X.map (ext0 (n := U.unop.len) (m := V.unop.len) θ.unop).op σ.1, by
    constructor
    · rw [← Functor.map_comp_apply, ← op_comp, const_ext0]
      exact σ.2.1
    · rw [← Functor.map_comp_apply, ← op_comp, δ0_ext0, op_comp, Functor.map_comp_apply, σ.2.2,
        ← Functor.map_comp_apply, ← op_comp]
      congr 2⟩
  map_id U := by
    ext σ : 3
    refine Subtype.ext ?_
    change X.map (ext0 (𝟙 ⦋U.unop.len⦌)).op σ.1 = σ.1
    rw [ext0_id]
    exact Functor.map_id_apply X _ σ.1
  map_comp {U V W} θ θ' := by
    ext σ : 3
    refine Subtype.ext ?_
    change X.map (ext0 (θ'.unop ≫ θ.unop)).op σ.1 = X.map (ext0 θ'.unop).op (X.map (ext0 θ.unop).op σ.1)
    rw [ext0_comp, op_comp, Functor.map_comp_apply]

end LMap

/-! ### The path object of `𝓕(E, S)` -/

section HS

variable {S E F : SSet.{u}} [S.Quasicategory] [F.Quasicategory] (p : E ⟶ S) (q : F ⟶ S)

/-- `W^{Δ[1]}` and its endpoint evaluations. -/
noncomputable abbrev Wpath (E S : SSet.{u}) [S.Quasicategory] : SSet.{u} := pathObj (FCore E S)

end HS

end Core

end StableAdams.SectionedFibrationClassification
