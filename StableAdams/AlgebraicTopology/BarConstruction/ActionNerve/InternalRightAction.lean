module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.PrefixProduct
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of an internal right action, in the product model `X ×_B G^r`

Stated for a group object `G` acting on the right on `X` in any cartesian monoidal category
with finite products (e.g. schemes over `B`).
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]

/-- A right action of a group object, with its laws stated on generalized points. -/
structure InternalRightAct (X G : C) [GrpObj G] where
  /-- The action map `X ⊗ G ⟶ X`. -/
  act : X ⊗ G ⟶ X
  act_one : ∀ {T : C} (x : T ⟶ X), lift x 1 ≫ act = x
  act_mul : ∀ {T : C} (x : T ⟶ X) (g h : T ⟶ G),
    lift (lift x g ≫ act) h ≫ act = lift x (g * h) ≫ act

variable {X G : C} [GrpObj G] (A : InternalRightAct X G)

/-- The action on `T`-points. -/
def InternalRightAct.pts (T : C) : RightActData (T ⟶ X) (T ⟶ G) where
  act x g := lift x g ≫ A.act
  act_one := A.act_one
  act_mul := A.act_mul

/-- The degree-`r` object `X ⊗ G^r`. -/
noncomputable abbrev nerveObj (X G : C) (r : ℕ) : C := X ⊗ ∏ᶜ fun _ : Fin r => G

/-- `T`-points of `X ⊗ G^r`. -/
noncomputable def nervePts {r : ℕ} (T : C) : (T ⟶ nerveObj X G r) ≃ (T ⟶ X) × (Fin r → (T ⟶ G)) where
  toFun h := (h ≫ fst _ _, fun k => h ≫ snd _ _ ≫ Pi.π _ k)
  invFun p := lift p.1 (Pi.lift p.2)
  left_inv h := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [lift_snd]
      exact Pi.hom_ext _ _ fun k => by simp
  right_inv p := by
    ext k
    · simp
    · simp

omit [GrpObj G] in
lemma nervePts_comp {r : ℕ} {T T' : C} (f : T' ⟶ T) (h : T ⟶ nerveObj X G r) :
    nervePts T' (f ≫ h) = (f ≫ (nervePts T h).1, fun k => f ≫ (nervePts T h).2 k) := by
  simp [nervePts]

omit [HasFiniteProducts C] in
lemma comp_prefixProd {T T' : C} {r : ℕ} (f : T' ⟶ T) (g : Fin r → (T ⟶ G)) (m : Fin (r + 1)) :
    f ≫ prefixProd g m = prefixProd (fun k => f ≫ g k) m := by
  induction m using Fin.induction with
  | zero => simp [MonObj.comp_one]
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, MonObj.comp_mul, ih]

omit [HasFiniteProducts C] in
lemma nerveOp_comp_pts {q r : ℕ} {T T' : C} (f : T' ⟶ T) (α : ⦋q⦌ ⟶ ⦋r⦌)
    (p : (T ⟶ X) × (Fin r → (T ⟶ G))) :
    nerveOp (A.pts T') α (f ≫ p.1, fun k => f ≫ p.2 k) =
      (f ≫ (nerveOp (A.pts T) α p).1, fun k => f ≫ (nerveOp (A.pts T) α p).2 k) := by
  simp only [nerveOp, InternalRightAct.pts]
  refine Prod.ext ?_ ?_
  · simp only
    rw [comp_lift_assoc, comp_prefixProd]
  · funext k
    simp only
    rw [MonObj.comp_mul, GrpObj.comp_inv, comp_prefixProd, comp_prefixProd]

/-- The simplicial operator of `α : [q] ⟶ [r]` on `X ⊗ G^r`. -/
noncomputable def nerveMap {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌) : nerveObj X G r ⟶ nerveObj X G q :=
  (nervePts _).symm (nerveOp (A.pts _) α (nervePts _ (𝟙 _)))

lemma nervePts_nerveMap {q r : ℕ} {T : C} (α : ⦋q⦌ ⟶ ⦋r⦌) (h : T ⟶ nerveObj X G r) :
    nervePts T (h ≫ nerveMap A α) = nerveOp (A.pts T) α (nervePts T h) := by
  rw [nerveMap, nervePts_comp, Equiv.apply_symm_apply]
  rw [← nerveOp_comp_pts A h α (nervePts _ (𝟙 (nerveObj X G r))), ← nervePts_comp,
    Category.comp_id]

/-- The simplicial object
`[r] ↦ X ⊗ G^r` with operators `(x, g) ↦ (x · P_{α 0}, (P_{α k}⁻¹ P_{α(k+1)})_k)`. -/
noncomputable def actionNerve : SimplicialObject C where
  obj r := nerveObj X G r.unop.len
  map α := nerveMap A α.unop
  map_id r := by
    apply (nervePts _).injective
    rw [← Category.id_comp (nerveMap A _), nervePts_nerveMap, unop_id, nerveOp_id]
  map_comp α β := by
    apply (nervePts _).injective
    rw [← Category.id_comp (nerveMap A _), nervePts_nerveMap, nervePts_nerveMap, unop_comp,
      nerveOp_comp, ← nervePts_nerveMap, Category.id_comp]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]
variable {X G : C} [GrpObj G] (A : InternalRightAct X G)

/-- Faces and degeneracies:
`d_0 (x, g) = (x g_0, g_1, …)`, `d_{j+1}` multiplies `g_j g_{j+1}`, `d_r` drops `g_{r-1}`, and
`s_i` inserts the identity at position `i`. -/
theorem internal_right_action_nerve_faces {q : ℕ} {T : C} :
    (∀ h : T ⟶ nerveObj X G (q + 1), nervePts T (h ≫ nerveMap A (SimplexCategory.δ 0)) =
      (lift (nervePts T h).1 ((nervePts T h).2 0) ≫ A.act, fun k => (nervePts T h).2 k.succ)) ∧
    (∀ h : T ⟶ nerveObj X G (q + 1), nervePts T (h ≫ nerveMap A (SimplexCategory.δ (Fin.last _))) =
      ((nervePts T h).1, fun k => (nervePts T h).2 k.castSucc)) ∧
    (∀ (j : Fin q) (h : T ⟶ nerveObj X G (q + 1)),
      nervePts T (h ≫ nerveMap A (SimplexCategory.δ j.succ.castSucc)) =
        ((nervePts T h).1, fun k => if k < j then (nervePts T h).2 k.castSucc
          else if k = j then (nervePts T h).2 k.castSucc * (nervePts T h).2 k.succ
          else (nervePts T h).2 k.succ)) ∧
    (∀ (i : Fin (q + 1)) (h : T ⟶ nerveObj X G q),
      nervePts T (h ≫ nerveMap A (SimplexCategory.σ i)) =
        ((nervePts T h).1, Fin.insertNth i 1 (nervePts T h).2)) :=
  ⟨fun h => by rw [nervePts_nerveMap, nerveOp_δ_zero]; rfl,
    fun h => by rw [nervePts_nerveMap, nerveOp_δ_last],
    fun j h => by rw [nervePts_nerveMap, nerveOp_δ_mid],
    fun i h => by rw [nervePts_nerveMap, nerveOp_σ]⟩

variable {X' : C} (A' : InternalRightAct X' G)

/-- An equivariant map, stated on points. -/
def InternalRightAct.IsEquivariant (f : X ⟶ X') : Prop :=
  ∀ {T : C} (x : T ⟶ X) (g : T ⟶ G), (lift x g ≫ A.act) ≫ f = lift (x ≫ f) g ≫ A'.act

omit [GrpObj G] in
lemma nervePts_whiskerRight {r : ℕ} {T : C} (f : X ⟶ X') (h : T ⟶ nerveObj X G r) :
    nervePts T (h ≫ (f ▷ ∏ᶜ fun _ : Fin r => G)) = ((nervePts T h).1 ≫ f, (nervePts T h).2) := by
  simp [nervePts]

lemma nerveMap_natural {q r : ℕ} (f : X ⟶ X') (hf : A.IsEquivariant A' f) (α : ⦋q⦌ ⟶ ⦋r⦌) :
    (f ▷ ∏ᶜ fun _ : Fin r => G) ≫ nerveMap A' α = nerveMap A α ≫ (f ▷ ∏ᶜ fun _ : Fin q => G) := by
  apply (nervePts _).injective
  rw [nervePts_nerveMap, nervePts_whiskerRight, ← Category.id_comp (f ▷ _),
    nervePts_whiskerRight, ← Category.id_comp (nerveMap A α), nervePts_nerveMap]
  simp only [nerveOp, InternalRightAct.pts]
  refine Prod.ext ?_ rfl
  exact (hf _ _).symm

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [HasFiniteProducts C]

/-- A simplicial right action of a constant group object on a simplicial object. -/
structure SimplicialRightAct (X : SimplicialObject C) (G : C) [GrpObj G] where
  /-- The degreewise actions. -/
  act : ∀ s : SimplexCategoryᵒᵖ, InternalRightAct (X.obj s) G
  equivariant : ∀ {s t : SimplexCategoryᵒᵖ} (α : s ⟶ t), (act s).IsEquivariant (act t) (X.map α)

variable {X : SimplicialObject C} {G : C} [GrpObj G] (A : SimplicialRightAct X G)

/-- The bisimplicial
object `(s, r) ↦ X_s ⊗ G^r`. -/
noncomputable def actionBisimplicial : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ C where
  obj s := actionNerve (A.act s)
  map {s t} α :=
    { app := fun r => X.map α ▷ ∏ᶜ fun _ : Fin r.unop.len => G
      naturality := fun r r' β =>
        (nerveMap_natural (A.act s) (A.act t) (X.map α) (A.equivariant α) β.unop).symm }
  map_id s := by
    ext r
    change X.map (𝟙 s) ▷ _ = 𝟙 _
    rw [X.map_id, MonoidalCategory.id_whiskerRight]
  map_comp α β := by
    ext r
    change X.map (α ≫ β) ▷ _ = (X.map α ▷ _) ≫ (X.map β ▷ _)
    rw [X.map_comp, MonoidalCategory.comp_whiskerRight]

/-- The diagonal in degree `s` is `X_s ⊗ G^s`. -/
lemma actionBisimplicial_diag_obj (s : SimplexCategoryᵒᵖ) :
    (bisimplicialDiag.obj (actionBisimplicial A)).obj s =
      (X.obj s ⊗ ∏ᶜ fun _ : Fin s.unop.len => G) := rfl

end StableAdams.AlgebraicPermutativeCategories
