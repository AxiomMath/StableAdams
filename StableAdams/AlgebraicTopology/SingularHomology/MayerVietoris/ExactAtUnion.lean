module

public import StableAdams.AlgebraicTopology.SingularHomology.MayerVietoris.FiniteOfAcyclic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mayer–Vietoris exactness at the union

Let `k` be a field and `A`, `B` subcomplexes of a simplicial set.

* `mvImages A B n`: the sum of the images of `H_{n+1}(A)` and `H_{n+1}(B)` in `H_{n+1}(A ∪ B)`;
* `phi0_mem_range`: a Mayer–Vietoris pair with `[∂a] = 0` in `H_n(A ∩ B)` has class in
  `mvImages A B n`;
* `fg_range`: the range of a linear map out of a finite-dimensional space is finitely generated.
-/

noncomputable section

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

section sub

universe u

variable {k : Type u} [Field k] {K : SSet.{u}} (A B : K.Subcomplex) (n : ℕ)

/-- The images of `H_{n+1}(A)` and `H_{n+1}(B)` in `H_{n+1}(A ∪ B)`. -/
def mvImages : Submodule k (H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) :=
  LinearMap.range (Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (ModuleCat.of k k)) (n + 1)) ⊔
    LinearMap.range (Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))
      (ModuleCat.of k k)) (n + 1))

/-- **Mayer–Vietoris exactness at `H_{n+1}(A ∪ B)`.** -/
lemma phi0_mem_range (p : MVpairs (k := k) A B n) (hp : Tmap A B n p = 0) : Phi0 A B n p ∈ mvImages A B n := by
  obtain ⟨⟨a, b⟩, ha, hb, hd⟩ := p
  rw [Tmap, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
  obtain ⟨w', hw'⟩ := hp
  have hw2 : ((Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})).d (n + 1) n).hom w' =
      liftL (A ⊓ B) n ⟨((Ch k K).d (n + 1) n).hom a, d_mem_inf A B n ha hb hd⟩ := hw'
  let w := chm (A ⊓ B).ι (n + 1) w'
  have hwS : w ∈ SubCh (R := k) (A ⊓ B) (n + 1) := map_mem_SubCh _ _ _
  have hdw : ((Ch k K).d (n + 1) n).hom w = ((Ch k K).d (n + 1) n).hom a := by
    change ((Ch k K).d (n + 1) n).hom (chm (A ⊓ B).ι (n + 1) w') = _
    rw [map_comm]
    change chm (A ⊓ B).ι n (((Ch k ((A ⊓ B : K.Subcomplex) : SSet.{u})).d (n + 1) n).hom w') = _
    rw [hw2, ι_liftL]
  have hcA' : a - w ∈ subChM (k := k) A (n + 1) := by
    change a - w ∈ SubCh (R := k) A (n + 1)
    rw [sub_eq_add_neg]
    exact SubCh_add A _ ha (SubCh_neg A _ (SubCh_mono inf_le_left _ hwS))
  have hcB' : b + w ∈ subChM (k := k) B (n + 1) := by
    change b + w ∈ SubCh (R := k) B (n + 1)
    exact SubCh_add B _ hb (SubCh_mono inf_le_right _ hwS)
  have hzA : ((Ch k K).d (n + 1) (n + 1 - 1)).hom (⟨a - w, hcA'⟩ : subChM (k := k) A (n + 1)).1 = 0 := by
    change ((Ch k K).d (n + 1) n).hom (a - w) = 0
    rw [map_sub, hdw, sub_self]
  have hzB : ((Ch k K).d (n + 1) (n + 1 - 1)).hom (⟨b + w, hcB'⟩ : subChM (k := k) B (n + 1)).1 = 0 := by
    change ((Ch k K).d (n + 1) n).hom (b + w) = 0
    rw [map_add, hdw, add_comm]; exact hd
  set aa := liftL A (n + 1) ⟨a - w, hcA'⟩
  set bb := liftL B (n + 1) ⟨b + w, hcB'⟩
  have key : sumLift A B n ⟨(a, b), ha, hb, hd⟩ =
      chm (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (n + 1) aa +
        chm (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (n + 1) bb := by
    apply liftL_eq
    rw [map_add, ← chm_comp, ← chm_comp]
    change chm A.ι (n + 1) aa + chm B.ι (n + 1) bb = a + b
    rw [ι_liftL, ι_liftL]
    exact sub_add_add_cancel a b w
  have hcls : (Submodule.Quotient.mk ⟨sumLift A B n ⟨(a, b), ha, hb, hd⟩, sumLift_cycle A B n _⟩ :
      H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) =
      Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) (ModuleCat.of k k)) (n + 1)
          (Submodule.Quotient.mk ⟨aa, liftL_cycle A (n + 1) _ hzA⟩) +
        Hmap (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) (ModuleCat.of k k))
          (n + 1) (Submodule.Quotient.mk ⟨bb, liftL_cycle B (n + 1) _ hzB⟩) := by
    rw [Hmap, Hmap, Submodule.mapQ_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
    congr 1
    exact Subtype.ext key
  change (Submodule.Quotient.mk ⟨sumLift A B n ⟨(a, b), ha, hb, hd⟩, sumLift_cycle A B n _⟩ :
    H (Ch k ((A ⊔ B : K.Subcomplex) : SSet.{u})) (n + 1)) ∈ mvImages A B n
  rw [hcls]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

lemma fg_range {M N : Type u} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Module.Finite k M]
    (f : M →ₗ[k] N) : (LinearMap.range f).FG := by
  rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top).map f

end sub

variable {k : Type} [Field k] {T : TopCat.{0}}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
