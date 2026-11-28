module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Ordered finite products of group objects

In a braided
cartesian monoidal category, the ordered product `f 0 ⊗ (f 1 ⊗ ⋯ ⊗ 𝟙)` of a `Fin n`-indexed family,
with its projections, lifts and extensionality, and the product group-object structure whose
operations are computed coordinatewise.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The ordered product `f 0 ⊗ (f 1 ⊗ (⋯ ⊗ 𝟙))`. -/
noncomputable def finProd : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, f => f 0 ⊗ finProd n (fun k => f k.succ)

/-- The projections of an ordered product. -/
noncomputable def finπ : {n : ℕ} → (f : Fin n → C) → (k : Fin n) → (finProd n f ⟶ f k)
  | _ + 1, _, ⟨0, _⟩ => fst _ _
  | _ + 1, f, ⟨k + 1, h⟩ => snd _ _ ≫ finπ (fun k => f k.succ) ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- The lift into an ordered product. -/
noncomputable def finLift : {n : ℕ} → (f : Fin n → C) → {W : C} → (∀ k, W ⟶ f k) → (W ⟶ finProd n f)
  | 0, _, W, _ => toUnit W
  | _ + 1, f, _, x => lift (x 0) (finLift (fun k => f k.succ) (fun k => x k.succ))

@[reassoc (attr := simp)]
lemma finLift_π : ∀ {n : ℕ} (f : Fin n → C) {W : C} (x : ∀ k, W ⟶ f k) (k : Fin n),
    finLift f x ≫ finπ f k = x k
  | _ + 1, _, _, _, ⟨0, _⟩ => lift_fst _ _
  | _ + 1, f, _, x, ⟨k + 1, h⟩ => by
    exact (lift_snd_assoc _ _ _).trans
      (finLift_π (fun k => f k.succ) (fun k => x k.succ) ⟨k, Nat.lt_of_succ_lt_succ h⟩)

lemma finProd_ext : ∀ {n : ℕ} (f : Fin n → C) {W : C} {u w : W ⟶ finProd n f},
    (∀ k, u ≫ finπ f k = w ≫ finπ f k) → u = w
  | 0, _, _, _, _, _ => toUnit_unique _ _
  | n + 1, f, _, u, w, h => by
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · refine finProd_ext (fun k => f k.succ) fun k => ?_
      have := h k.succ
      exact (Category.assoc _ _ _).trans (this.trans (Category.assoc _ _ _).symm)

lemma finLift_eta {n : ℕ} (f : Fin n → C) {W : C} (u : W ⟶ finProd n f) :
    finLift f (fun k => u ≫ finπ f k) = u :=
  finProd_ext f fun k => by simp

lemma comp_finLift {n : ℕ} (f : Fin n → C) {W W' : C} (g : W' ⟶ W) (x : ∀ k, W ⟶ f k) :
    g ≫ finLift f x = finLift f (fun k => g ≫ x k) :=
  finProd_ext f fun k => by simp

section grp

variable [BraidedCategory C]

/-- The product group-object structure on an ordered product of group objects. -/
@[instance_reducible]
noncomputable def finProdGrp : {n : ℕ} → (f : Fin n → C) → [∀ k, GrpObj (f k)] → GrpObj (finProd n f)
  | 0, _, _ => GrpObj.instTensorUnit
  | _ + 1, f, _ =>
    letI := finProdGrp (fun k => f k.succ)
    GrpObj.tensorObj.instTensorObj

noncomputable instance {n : ℕ} (f : Fin n → C) [∀ k, GrpObj (f k)] : GrpObj (finProd n f) :=
  finProdGrp f

instance isMonHom_finπ : ∀ {n : ℕ} (f : Fin n → C) [∀ k, GrpObj (f k)] (k : Fin n),
    IsMonHom (finπ f k)
  | _ + 1, f, _, ⟨0, _⟩ => by
    let _ := finProdGrp (fun k => f k.succ)
    show IsMonHom (fst (f 0) (finProd _ (fun k => f k.succ)))
    infer_instance
  | _ + 1, f, _, ⟨k + 1, h⟩ => by
    let _ := finProdGrp (fun k => f k.succ)
    have := isMonHom_finπ (fun k => f k.succ) ⟨k, Nat.lt_of_succ_lt_succ h⟩
    show IsMonHom (snd (f 0) (finProd _ (fun k => f k.succ)) ≫ _)
    infer_instance

variable {n : ℕ} (f : Fin n → C) [∀ k, GrpObj (f k)] {W : C}

@[simp] lemma mul_finπ (g h : W ⟶ finProd n f) (k : Fin n) :
    (g * h) ≫ finπ f k = (g ≫ finπ f k) * (h ≫ finπ f k) :=
  MonObj.mul_comp _ _ _

@[simp] lemma one_finπ (k : Fin n) : (1 : W ⟶ finProd n f) ≫ finπ f k = 1 :=
  MonObj.one_comp _

lemma finLift_mul (x y : ∀ k, W ⟶ f k) :
    finLift f (fun k => x k * y k) = finLift f x * finLift f y :=
  finProd_ext f fun k => by simp

end grp

end StableAdams.AlgebraicPermutativeCategories
