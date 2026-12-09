module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HypercoverDescent.AugmentedRealization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coskeleta of augmented simplicial spaces, concretely

Let `Y : Δᵒᵖ ⥤ TopCat` with augmentation `ε : Y ⟶ const T`. For `k : ℕ`, the `k`-coskeleton over
`T` has `q`-th level the space of families `y⟨j, θ⟩ ∈ Y_j`, indexed by `j ≤ k` and simplicial
operators `θ : ⦋j⦌ ⟶ ⦋q⦌`, compatible with every operator `α : ⦋j'⦌ ⟶ ⦋j⦌`
(`Y(α) y⟨j, θ⟩ = y⟨j', α ≫ θ⟩`) and with all vertices over one point of `T` (subspace of the
product). Simplicial operators act by precomposition.

* `cosk ε k`, its unit `η ε k : Y ⟶ cosk ε k`, its augmentation `aug ε k`, and the restriction
  `res ε k : cosk ε (k+1) ⟶ cosk ε k`;
* `evHomeo`: for `q ≤ k`, evaluation at the identity is a homeomorphism `(cosk ε k)_q ≃ₜ Y_q`,
  inverse to the unit.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace Cosk

variable {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} {T : TopCat.{u}}
  (ε : Y ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T)

/-- The index set of a family: `(j, θ)` with `j ≤ k`, `θ : ⦋j⦌ ⟶ ⦋q⦌`. -/
abbrev Idx (k q : ℕ) := Σ j : Fin (k + 1), (⦋j.val⦌ ⟶ ⦋q⦌)

/-- The ambient product. -/
abbrev Amb (k q : ℕ) := ∀ p : Idx k q, Y.obj (op ⦋p.1.val⦌)

/-- **The compatible families.** -/
def Fam (k q : ℕ) : Set (Amb (Y := Y) k q) :=
  {y | (∀ (j j' : Fin (k + 1)) (α : ⦋j'.val⦌ ⟶ ⦋j.val⦌) (θ : ⦋j.val⦌ ⟶ ⦋q⦌),
      Y.map α.op (y ⟨j, θ⟩) = y ⟨j', α ≫ θ⟩) ∧
    ∀ θ θ' : ⦋0⦌ ⟶ ⦋q⦌, ε.app _ (y ⟨0, θ⟩) = ε.app _ (y ⟨0, θ'⟩)}

lemma fam_map {k q : ℕ} {y : Amb (Y := Y) k q} (hy : y ∈ Fam ε k q) (j j' : Fin (k + 1))
    (α : ⦋j'.val⦌ ⟶ ⦋j.val⦌) (θ : ⦋j.val⦌ ⟶ ⦋q⦌) : Y.map α.op (y ⟨j, θ⟩) = y ⟨j', α ≫ θ⟩ :=
  hy.1 j j' α θ

/-- Precomposition. -/
def pre {k q q' : ℕ} (β : ⦋q'⦌ ⟶ ⦋q⦌) (y : Amb (Y := Y) k q) : Amb (Y := Y) k q' :=
  fun p => y ⟨p.1, p.2 ≫ β⟩

lemma pre_mem {k q q' : ℕ} (β : ⦋q'⦌ ⟶ ⦋q⦌) {y : Amb (Y := Y) k q} (hy : y ∈ Fam ε k q) :
    pre β y ∈ Fam ε k q' := by
  refine ⟨fun j j' α θ => ?_, fun θ θ' => hy.2 _ _⟩
  change Y.map α.op (y ⟨j, θ ≫ β⟩) = y ⟨j', (α ≫ θ) ≫ β⟩
  rw [Category.assoc]
  exact hy.1 j j' α (θ ≫ β)

lemma continuous_pre {k q q' : ℕ} (β : ⦋q'⦌ ⟶ ⦋q⦌) :
    Continuous (pre (Y := Y) (k := k) β) :=
  continuous_pi fun _ => continuous_apply _

/-- **The `k`-coskeleton over `T`.** -/
def cosk (k : ℕ) : SimplexCategoryᵒᵖ ⥤ TopCat.{u} where
  obj m := TopCat.of (Fam ε k m.unop.len)
  map {m m'} β := TopCat.ofHom ⟨fun y => ⟨pre β.unop y.1, pre_mem ε β.unop y.2⟩,
    ((continuous_pre β.unop).comp continuous_subtype_val).subtype_mk _⟩
  map_id m := by
    ext y p
    change y.1 ⟨p.1, p.2 ≫ 𝟙 _⟩ = y.1 p
    rw [Category.comp_id]
  map_comp {m m' m''} β γ := by
    ext y p
    change y.1 ⟨p.1, p.2 ≫ (γ.unop ≫ β.unop)⟩ = y.1 ⟨p.1, (p.2 ≫ γ.unop) ≫ β.unop⟩
    rw [Category.assoc]

lemma cosk_map_apply {k : ℕ} {m m' : SimplexCategoryᵒᵖ} (β : m ⟶ m') (y : (cosk ε k).obj m)
    (p : Idx k m'.unop.len) : ((cosk ε k).map β y).1 p = y.1 ⟨p.1, p.2 ≫ β.unop⟩ := rfl

/-- The family of a point: `x ↦ (Y(θ) x)_θ`. -/
def famOf {k q : ℕ} (x : Y.obj (op ⦋q⦌)) : Amb (Y := Y) k q := fun p => Y.map p.2.op x

lemma famOf_mem {k q : ℕ} (x : Y.obj (op ⦋q⦌)) : famOf (k := k) x ∈ Fam ε k q := by
  refine ⟨fun j j' α θ => ?_, fun θ θ' => ?_⟩
  · change Y.map α.op (Y.map θ.op x) = Y.map (α ≫ θ).op x
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  · change ε.app _ (Y.map θ.op x) = ε.app _ (Y.map θ'.op x)
    rw [AugRealization.ε_map ε θ x, AugRealization.ε_map ε θ' x]

/-- **The unit** `Y ⟶ cosk k`. -/
def η (k : ℕ) : Y ⟶ cosk ε k where
  app m := TopCat.ofHom ⟨fun x => ⟨famOf (k := k) (q := m.unop.len) x, famOf_mem ε x⟩,
    Continuous.subtype_mk (show Continuous (famOf (Y := Y) (k := k) (q := m.unop.len)) from
      continuous_pi fun p => (Y.map p.2.op).hom.continuous) _⟩
  naturality {m m'} β := by
    ext x
    refine Subtype.ext (funext fun p => ?_)
    change Y.map p.2.op (Y.map β x) = Y.map (p.2 ≫ β.unop).op x
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    rfl

/-- **The augmentation of the coskeleton** (evaluation at the vertex `0`). -/
def aug (k : ℕ) : cosk ε k ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T where
  app m := TopCat.ofHom ⟨fun y => ε.app _ (y.1 ⟨0, SimplexCategory.const _ _ 0⟩),
    (ε.app _).hom.continuous.comp ((continuous_apply _).comp continuous_subtype_val)⟩
  naturality {m m'} β := by
    ext y
    exact y.2.2 _ _

lemma η_aug (k : ℕ) : η ε k ≫ aug ε k = ε := by
  ext m x
  exact AugRealization.ε_map ε (SimplexCategory.const ⦋0⦌ m.unop 0) x

/-- **The restriction** `cosk (k+1) ⟶ cosk k`. -/
def res (k : ℕ) : cosk ε (k + 1) ⟶ cosk ε k where
  app m := TopCat.ofHom ⟨fun y => ⟨fun p => y.1 ⟨p.1.castSucc, p.2⟩,
    ⟨fun j j' α θ => y.2.1 j.castSucc j'.castSucc α θ, fun θ θ' => y.2.2 θ θ'⟩⟩,
    Continuous.subtype_mk (show Continuous (fun y : Fam ε (k + 1) m.unop.len =>
        (fun p : Idx k m.unop.len => y.1 ⟨p.1.castSucc, p.2⟩)) from
      continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val) _⟩
  naturality _ _ _ := rfl

lemma res_aug (k : ℕ) : res ε k ≫ aug ε k = aug ε (k + 1) := by
  ext m y
  rfl

/-! ### Low levels -/

/-- Evaluation at the identity, for `q ≤ k`. -/
def ev {k q : ℕ} (hq : q ≤ k) (y : (cosk ε k).obj (op ⦋q⦌)) : Y.obj (op ⦋q⦌) :=
  y.1 ⟨⟨q, Nat.lt_succ_of_le hq⟩, 𝟙 _⟩

lemma famOf_ev {k q : ℕ} (hq : q ≤ k) (y : (cosk ε k).obj (op ⦋q⦌)) :
    famOf (k := k) (ev ε hq y) = y.1 := by
  funext p
  change Y.map p.2.op (y.1 ⟨⟨q, _⟩, 𝟙 _⟩) = y.1 p
  rw [fam_map ε y.2 ⟨q, Nat.lt_succ_of_le hq⟩ p.1 p.2 (𝟙 _), Category.comp_id]

/-- **Low levels of the coskeleton are the levels of `Y`.** -/
def evHomeo {k q : ℕ} (hq : q ≤ k) : (cosk ε k).obj (op ⦋q⦌) ≃ₜ Y.obj (op ⦋q⦌) where
  toFun := ev ε hq
  invFun x := (η ε k).app _ x
  left_inv y := Subtype.ext (famOf_ev ε hq y)
  right_inv x := by
    change Y.map (𝟙 _).op x = x
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  continuous_toFun := (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := ((η ε k).app _).hom.continuous

end Cosk

end StableAdams.EtaleHomotopyType
