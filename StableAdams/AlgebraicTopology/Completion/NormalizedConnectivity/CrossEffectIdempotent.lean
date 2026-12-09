module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.Pi
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cross-effect idempotents and finite products of simplicial modules

**Abstract cross-effect algebra.** In a preadditive category, let `χ : Finset ι → End X` be a
commutative idempotent family with `χ ∅ = 𝟙` and `χ (U ∪ V) = χ U ≫ χ V` (in the applications
`χ U` is induced by "zero the coordinates in `U`"). Put

`εS S = Σ_{U ⊆ S} (-1)^{|U|} χ U`  (the joint "cross effect" projection of the coordinates in `S`),
`eS S = εS S ≫ χ Sᶜ`               (the cross effect of exactly the coordinates in `S`).

* `εS_insert`: `εS (insert a S) = εS S - εS S ≫ χ {a}`;
* `εS_idem`, `eS_idem`: both are idempotent; `χ_comm_εS`: `χ V` commutes with `εS S`;
* `εS_comp_χ_mem`: `εS S ≫ χ {a} = 0` for `a ∈ S`;
* **`sum_eS`**: `Σ_S eS S = 𝟙` (the cross-effect decomposition of the identity);
* `eS_of_subset`, `eS_comp_χ_compl_eq_zero`: behaviour against `χ Dᶜ` ("keep only `D`").

**Products.** `piS N` is the product `∏ᵢ N i` of a finite family of simplicial modules
(degreewise the product module); `zeroOn N U : piS N ⟶ piS N` zeroes the coordinates in `U`;
`projS`, `inclS` are the coordinate projection and inclusion.
-/

open CategoryTheory Limits Opposite Simplicial

universe u v w

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

/-! ### The abstract cross-effect algebra -/

section Abstract

set_option linter.unusedSectionVars false

variable {𝒞 : Type v} [Category.{w} 𝒞] [Preadditive 𝒞] {X : 𝒞} {ι : Type*} [DecidableEq ι]
  (χ : Finset ι → (X ⟶ X))

/-- `εS S = Σ_{U ⊆ S} (-1)^{|U|} χ U`. -/
def εS (S : Finset ι) : X ⟶ X := ∑ U ∈ S.powerset, ((-1 : ℤ) ^ U.card) • χ U

variable {χ} (h0 : χ ∅ = 𝟙 X) (hχ : ∀ U V, χ (U ∪ V) = χ U ≫ χ V)
include hχ

lemma χ_comm (U V : Finset ι) : χ U ≫ χ V = χ V ≫ χ U := by
  rw [← hχ, ← hχ, Finset.union_comm]

lemma χ_idem (U : Finset ι) : χ U ≫ χ U = χ U := by
  rw [← hχ, Finset.union_self]

lemma χ_comm_εS (V S : Finset ι) : χ V ≫ εS χ S = εS χ S ≫ χ V := by
  simp only [εS, Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, χ_comm hχ V]

omit hχ in
include h0 in
lemma εS_empty : εS χ (∅ : Finset ι) = 𝟙 X := by
  simp [εS, h0]

lemma εS_insert {a : ι} {S : Finset ι} (ha : a ∉ S) :
    εS χ (insert a S) = εS χ S - εS χ S ≫ χ {a} := by
  rw [εS, Finset.sum_powerset_insert ha, εS, Preadditive.sum_comp, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U hU => ?_
  have haU : a ∉ U := fun h => ha (Finset.mem_powerset.1 hU h)
  rw [Finset.card_insert_of_notMem haU, Finset.insert_eq, hχ, χ_comm hχ, Preadditive.zsmul_comp,
    pow_succ, mul_neg_one, neg_smul]

include h0 in
lemma εS_idem (S : Finset ι) : εS χ S ≫ εS χ S = εS χ S := by
  induction S using Finset.induction_on with
  | empty => rw [εS_empty h0, Category.comp_id]
  | insert a S ha ih =>
    rw [εS_insert hχ ha]
    have hze : χ {a} ≫ εS χ S = εS χ S ≫ χ {a} := χ_comm_εS hχ {a} S
    have h1 : (𝟙 X - χ {a}) ≫ εS χ S = εS χ S ≫ (𝟙 X - χ {a}) := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, hze, Category.id_comp,
        Category.comp_id]
    have h2 : (𝟙 X - χ {a}) ≫ (𝟙 X - χ {a}) = 𝟙 X - χ {a} := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, χ_idem hχ, Category.id_comp,
        Category.comp_id, sub_self, sub_zero]
    have e : εS χ S - εS χ S ≫ χ {a} = εS χ S ≫ (𝟙 X - χ {a}) := by
      rw [Preadditive.comp_sub, Category.comp_id]
    rw [e, Category.assoc, ← Category.assoc (𝟙 X - χ {a}), h1, Category.assoc, h2,
      ← Category.assoc, ih]

lemma εS_comp_χ_mem {a : ι} {S : Finset ι} (ha : a ∈ S) : εS χ S ≫ χ {a} = 0 := by
  have hS : S = insert a (S.erase a) := (Finset.insert_erase ha).symm
  rw [hS, εS_insert hχ (Finset.notMem_erase a S), Preadditive.sub_comp, Category.assoc,
    χ_idem hχ, sub_self]

variable [Fintype ι]

include h0 in
lemma sum_εS_χ (T : Finset ι) : ∀ V : Finset ι, Disjoint T V →
    ∑ S ∈ T.powerset, εS χ S ≫ χ (S ∪ V)ᶜ = χ (T ∪ V)ᶜ := by
  induction T using Finset.induction_on with
  | empty => intro V _; simp [εS_empty h0]
  | insert a T ha ih =>
    intro V hV
    have haV : a ∉ V := Finset.disjoint_left.1 hV (Finset.mem_insert_self a T)
    have hTV : Disjoint T V := Finset.disjoint_of_subset_left (Finset.subset_insert a T) hV
    have hTaV : Disjoint T (insert a V) := Finset.disjoint_insert_right.2 ⟨ha, hTV⟩
    rw [Finset.sum_powerset_insert ha]
    have e : ∀ S ∈ T.powerset, εS χ (insert a S) ≫ χ (insert a S ∪ V)ᶜ =
        εS χ S ≫ χ (S ∪ insert a V)ᶜ - εS χ S ≫ χ (S ∪ V)ᶜ := by
      intro S hS
      have haS : a ∉ S := fun h => ha (Finset.mem_powerset.1 hS h)
      rw [εS_insert hχ haS, Preadditive.sub_comp, Category.assoc, ← hχ]
      have hW1 : (insert a S ∪ V)ᶜ = (S ∪ insert a V)ᶜ := by
        ext x; simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_insert]; tauto
      have hW2 : {a} ∪ (insert a S ∪ V)ᶜ = (S ∪ V)ᶜ := by
        ext x
        by_cases hx : x = a
        · subst hx; simp [haS, haV]
        · simp [hx]
      rw [hW2, hW1]
    rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ih V hTV, ih (insert a V) hTaV]
    have : T ∪ insert a V = insert a T ∪ V := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [this]
    abel

omit hχ in
variable (χ) in
/-- `eS S = εS S ≫ χ Sᶜ`: the cross effect of exactly the coordinates in `S`. -/
def eS (S : Finset ι) : X ⟶ X := εS χ S ≫ χ Sᶜ

include h0 in
/-- **The cross-effect decomposition of the identity.** -/
theorem sum_eS : ∑ S ∈ (Finset.univ : Finset ι).powerset, eS χ S = 𝟙 X := by
  have := sum_εS_χ h0 hχ Finset.univ ∅ (Finset.disjoint_empty_right _)
  simp only [Finset.union_empty, Finset.compl_univ, h0] at this
  exact this

include h0 in
lemma eS_idem (S : Finset ι) : eS χ S ≫ eS χ S = eS χ S := by
  have hc := χ_comm_εS hχ Sᶜ S
  calc (εS χ S ≫ χ Sᶜ) ≫ (εS χ S ≫ χ Sᶜ) = εS χ S ≫ (χ Sᶜ ≫ εS χ S) ≫ χ Sᶜ := by
        simp only [Category.assoc]
    _ = εS χ S ≫ (εS χ S ≫ χ Sᶜ) ≫ χ Sᶜ := by rw [hc]
    _ = (εS χ S ≫ εS χ S) ≫ (χ Sᶜ ≫ χ Sᶜ) := by simp only [Category.assoc]
    _ = εS χ S ≫ χ Sᶜ := by rw [εS_idem h0 hχ, χ_idem hχ]

lemma χ_comm_eS (V S : Finset ι) : χ V ≫ eS χ S = eS χ S ≫ χ V := by
  rw [eS, ← Category.assoc, χ_comm_εS hχ, Category.assoc, χ_comm hχ, Category.assoc]

/-- If `S ⊆ D`, then `eS S` factors through "keep only `D`". -/
lemma eS_of_subset {S D : Finset ι} (h : S ⊆ D) : χ Dᶜ ≫ eS χ S = eS χ S := by
  have hW : Sᶜ ∪ Dᶜ = Sᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_compl]
    constructor
    · rintro (h1 | h1)
      · exact h1
      · exact fun hx => h1 (h hx)
    · exact Or.inl
  rw [χ_comm_eS hχ, eS, Category.assoc, ← hχ, hW]

/-- If some `a ∈ S` is not in `D`, then "keep only `D`" kills `eS S`. -/
lemma eS_comp_χ_compl_eq_zero {S D : Finset ι} {a : ι} (haS : a ∈ S) (haD : a ∉ D) :
    eS χ S ≫ χ Dᶜ = 0 := by
  have hW : {a} ∪ Dᶜ = Dᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_compl]
    constructor
    · rintro (rfl | h)
      · exact haD
      · exact h
    · exact Or.inr
  have e : χ Dᶜ = χ {a} ≫ χ Dᶜ := by rw [← hχ, hW]
  rw [e, eS, Category.assoc, ← Category.assoc (χ Sᶜ), χ_comm hχ Sᶜ, Category.assoc,
    ← Category.assoc (εS χ S), εS_comp_χ_mem hχ haS, zero_comp]

end Abstract

/-! ### Finite products of simplicial modules -/

section Pi

variable {R : Type u} [CommRing R] {ι : Type} (N : ι → SimplicialObject (ModuleCat.{u} R))

/-- **The product** `∏ᵢ N i` of a family of simplicial modules, degreewise. -/
abbrev piS : SimplicialObject (ModuleCat.{u} R) where
  obj p := ModuleCat.of R (∀ i, (N i).obj p)
  map θ := ModuleCat.ofHom (LinearMap.pi fun i => ((N i).map θ).hom.comp (LinearMap.proj i))
  map_id p := by
    ext x : 2
    funext i
    change ((N i).map (𝟙 p)).hom (x i) = x i
    rw [(N i).map_id]; rfl
  map_comp θ θ' := by
    ext x : 2
    funext i
    change ((N i).map (θ ≫ θ')).hom (x i) = ((N i).map θ').hom (((N i).map θ).hom (x i))
    rw [(N i).map_comp]; rfl

@[simp] lemma piS_map_apply {p p' : SimplexCategoryᵒᵖ} (θ : p ⟶ p') (x : (piS N).obj p) (i : ι) :
    (((piS N).map θ).hom x) i = ((N i).map θ).hom (x i) := rfl

variable [DecidableEq ι]

/-- Zeroing the coordinates in `U`, degreewise. -/
def zeroOnL (U : Finset ι) (p : SimplexCategoryᵒᵖ) : (piS N).obj p →ₗ[R] (piS N).obj p where
  toFun x i := if i ∈ U then 0 else x i
  map_add' x y := by
    funext i
    change (if i ∈ U then 0 else x i + y i) = (if i ∈ U then 0 else x i) + (if i ∈ U then 0 else y i)
    split_ifs <;> simp
  map_smul' c x := by
    funext i
    change (if i ∈ U then 0 else c • x i) = c • (if i ∈ U then 0 else x i)
    split_ifs <;> simp

/-- Zeroing the coordinates in `U`. -/
def zeroOn (U : Finset ι) : piS N ⟶ piS N where
  app p := ModuleCat.ofHom (zeroOnL N U p)
  naturality _ _ θ := by
    ext x : 2
    funext i
    change (if i ∈ U then 0 else ((N i).map θ).hom (x i)) =
      ((N i).map θ).hom (if i ∈ U then 0 else x i)
    split_ifs <;> simp

lemma zeroOn_apply {p : SimplexCategoryᵒᵖ} (U : Finset ι) (x : (piS N).obj p) (i : ι) :
    (((zeroOn N U).app p).hom x) i = if i ∈ U then 0 else x i := rfl

lemma zeroOn_empty : zeroOn N (∅ : Finset ι) = 𝟙 _ := by
  ext p x : 3
  funext i
  rw [zeroOn_apply]
  simp

lemma zeroOn_union (U V : Finset ι) : zeroOn N (U ∪ V) = zeroOn N U ≫ zeroOn N V := by
  ext p x : 3
  funext i
  change _ = (((zeroOn N V).app p).hom (((zeroOn N U).app p).hom x)) i
  rw [zeroOn_apply, zeroOn_apply, zeroOn_apply]
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV]

/-- The coordinate projection. -/
def projS (i : ι) : piS N ⟶ N i where
  app _ := ModuleCat.ofHom (LinearMap.proj i)
  naturality _ _ _ := rfl

/-- The coordinate inclusion. -/
def inclS (i : ι) : N i ⟶ piS N where
  app p := ModuleCat.ofHom (LinearMap.single R (fun j => (N j).obj p) i)
  naturality p p' θ := by
    ext x : 2
    funext j
    change Pi.single (M := fun j => (N j).obj p') i (((N i).map θ).hom x) j =
      ((N j).map θ).hom (Pi.single (M := fun j => (N j).obj p) i x j)
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

omit [DecidableEq ι] in
lemma projS_apply {p : SimplexCategoryᵒᵖ} (i : ι) (x : (piS N).obj p) :
    ((projS N i).app p).hom x = x i := rfl

lemma inclS_apply {p : SimplexCategoryᵒᵖ} (i : ι) (x : (N i).obj p) :
    ((inclS N i).app p).hom x = Pi.single i x := rfl

end Pi

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
