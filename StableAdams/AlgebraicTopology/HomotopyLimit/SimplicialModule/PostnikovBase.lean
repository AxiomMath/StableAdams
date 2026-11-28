module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovQuotient
public import StableAdams.AlgebraicTopology.Completion.HomotopyLimit.ProKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovTower
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovInduction
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.StrictlyProZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Postnikov base case and the homology-level derived-limit theorem

* `bd0Sub G m`: the simplices all of whose vertices are Moore `0`-boundaries; `T(0) ⊆ bd0Sub`.
* `bd0Q G = G / bd0Sub G`, `a0Map : postQ G 0 ⟶ bd0Q G`; **`mooreAcyclic_kerS_a0Map`**: its kernel
  `bd0Sub / T(0)` is Moore-acyclic; **`bd0Diag_map_eq_zero`**: `bd0Q (K j') ⟶ bd0Q (K j)` vanishes
  whenever `H₀(K g) = 0`.
* **`holimM_postDiag_zero`**: over a thin cofiltered index, pro-zero `H₀(K)` makes
  `holimM (postDiag K 0)` acyclic.
* **`holimM_acyclic_of_proZero`**: **if `H_n(K)` is pro-zero for every `n`, then `holimM K` is
  Moore-acyclic** (Postnikov induction with `holimM_postDiag_succ`, then the passage to the limit
  `holimM_acyclic_of_postnikov`).
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology AlgebraicGeometry HomotopicalAlgebra
  StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

section single

variable (G : SimplicialObject (ModuleCat.{w} R))

/-- **The simplices whose vertices are Moore `0`-boundaries.** -/
def bd0Sub (m : SimplexCategoryᵒᵖ) : Submodule R (G.obj m) where
  carrier := {x | ∀ φ : m ⟶ op ⦋0⦌, ∃ v : G _⦋1⦌, (G.δ 1).hom v = 0 ∧ (G.δ 0).hom v = (G.map φ).hom x}
  add_mem' {x y} hx hy φ := by
    obtain ⟨v, hv1, hv0⟩ := hx φ
    obtain ⟨v', hv1', hv0'⟩ := hy φ
    exact ⟨v + v', by rw [map_add, hv1, hv1', add_zero], by rw [map_add, map_add, hv0, hv0']⟩
  zero_mem' φ := ⟨0, map_zero _, by rw [map_zero, map_zero]⟩
  smul_mem' c x hx φ := by
    obtain ⟨v, hv1, hv0⟩ := hx φ
    exact ⟨c • v, by rw [map_smul, hv1, smul_zero], by rw [map_smul, map_smul, hv0]⟩

lemma map_mem_bd0Sub {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') {x : G.obj m} (hx : x ∈ bd0Sub G m) :
    (G.map θ).hom x ∈ bd0Sub G m' := fun φ => by
  obtain ⟨v, hv1, hv0⟩ := hx (θ ≫ φ)
  refine ⟨v, hv1, hv0.trans ?_⟩
  rw [G.map_comp]; rfl

lemma truncSub_zero_le_bd0Sub (m : SimplexCategoryᵒᵖ) : truncSub G 0 m ≤ bd0Sub G m :=
  fun x hx φ => ⟨0, map_zero _, by rw [map_zero, hx 0 le_rfl φ]⟩

/-- The base quotient. -/
def bd0Q : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (G.obj m ⧸ bd0Sub G m)
  map θ := ModuleCat.ofHom ((bd0Sub G _).mapQ (bd0Sub G _) (G.map θ).hom
    fun _ hx => map_mem_bd0Sub G θ hx)
  map_id m := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (𝟙 m)).hom y) = Submodule.Quotient.mk y
    rw [G.map_id]; rfl
  map_comp θ θ' := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((G.map (θ ≫ θ')).hom y) =
      Submodule.Quotient.mk ((G.map θ').hom ((G.map θ).hom y))
    rw [G.map_comp]; rfl

/-- `postQ G 0 ⟶ bd0Q G`. -/
def a0Map : postQ G 0 ⟶ bd0Q G where
  app m := ModuleCat.ofHom ((truncSub G 0 m).mapQ (bd0Sub G m) LinearMap.id
    fun x hx => truncSub_zero_le_bd0Sub G m hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

lemma a0Map_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((a0Map G).app m).hom :=
  fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- **The kernel of `a0Map` is Moore-acyclic.** -/
theorem mooreAcyclic_kerS_a0Map : MooreAcyclic (kerS (a0Map G)) := by
  have hmem : ∀ {m} (y : (kerS (a0Map G)).obj m), ∃ x : G.obj m, x ∈ bd0Sub G m ∧
      (Submodule.Quotient.mk x : (postQ G 0).obj m) = y.1 := fun y => by
    obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ y.1
    refine ⟨x, ?_, hx⟩
    have := y.2
    rw [LinearMap.mem_ker, ← hx] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this
  refine ⟨fun y => ?_, fun k y hy => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := hmem y
    obtain ⟨v, hv1, hv0'⟩ := hx (𝟙 _)
    have hv0 : (G.δ 0).hom v = x := by rw [hv0', G.map_id]; rfl
    have hvb : v ∈ bd0Sub G (op ⦋1⦌) := fun φ => by
      have hns : ¬ Function.Surjective φ.unop.toOrderHom := fun h => by
        have := Fintype.card_le_of_surjective _ h
        simp only [Fintype.card_fin] at this
        omega
      obtain ⟨i, θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective φ.unop hns
      have hφ : φ = (SimplexCategory.δ i).op ≫ θ'.op := by
        rw [← op_comp, ← hθ]; rfl
      rw [hφ, G.map_comp]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
      · change ∃ w : G _⦋1⦌, _ ∧ (G.δ 0).hom w = (G.map θ'.op).hom ((G.δ 0).hom v)
        rw [hv0]; exact hx θ'.op
      · change ∃ w : G _⦋1⦌, _ ∧ (G.δ 0).hom w = (G.map θ'.op).hom ((G.δ i.succ).hom v)
        rw [Fin.fin_one_eq_zero i]
        change ∃ w : G _⦋1⦌, _ ∧ (G.δ 0).hom w = (G.map θ'.op).hom ((G.δ 1).hom v)
        rw [hv1, map_zero]
        exact ⟨0, map_zero _, map_zero _⟩
    refine ⟨⟨Submodule.Quotient.mk v, (Submodule.Quotient.mk_eq_zero _).2 hvb⟩, ?_, ?_⟩
    · apply Subtype.ext
      change (Submodule.Quotient.mk ((G.δ 1).hom v) : (postQ G 0).obj _) = 0
      rw [hv1]; rfl
    · apply Subtype.ext
      change (Submodule.Quotient.mk ((G.δ 0).hom v) : (postQ G 0).obj _) = y.1
      rw [hv0, hxy]
  · obtain ⟨x, -, hxy⟩ := hmem y
    have hface : ∀ i : Fin (k + 2), (G.δ i).hom x ∈ truncSub G 0 (op ⦋k⦌) := fun i => by
      have h : ((postQ G 0).δ i).hom y.1 = 0 := congrArg Subtype.val (hy i)
      rw [← hxy] at h
      change (Submodule.Quotient.mk ((G.δ i).hom x) : (postQ G 0).obj _) = 0 at h
      exact (Submodule.Quotient.mk_eq_zero _).1 h
    have hx0 := mem_truncSub_of_faces G 0 (Nat.zero_le k) x hface
    refine ⟨0, fun _ => map_zero _, ?_⟩
    rw [map_zero]
    exact Subtype.ext (hxy.symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hx0)).symm

end single

section functorial

variable {A B : SimplicialObject (ModuleCat.{w} R)}

lemma map_mem_bd0Sub_of_hom (f : A ⟶ B) {m : SimplexCategoryᵒᵖ} {x : A.obj m}
    (hx : x ∈ bd0Sub A m) : (f.app m).hom x ∈ bd0Sub B m := fun φ => by
  obtain ⟨v, hv1, hv0⟩ := hx φ
  refine ⟨(f.app _).hom v, by rw [app_δ_apply, hv1, map_zero], ?_⟩
  rw [app_δ_apply, hv0, app_map_apply]

/-- Functoriality of the base quotient. -/
def bd0Map (f : A ⟶ B) : bd0Q A ⟶ bd0Q B where
  app m := ModuleCat.ofHom ((bd0Sub A m).mapQ (bd0Sub B m) (f.app m).hom
    fun _ hx => map_mem_bd0Sub_of_hom f hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((f.app m').hom ((A.map θ).hom y)) =
      Submodule.Quotient.mk ((B.map θ).hom ((f.app m).hom y))
    rw [app_map_apply]

end functorial

section diagram

variable {J : Type u₁} [Category.{v₁} J] (K : J ⥤ SimplicialObject (ModuleCat.{w} R))

/-- The base quotient diagram. -/
def bd0Diag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := bd0Q (K.obj j)
  map g := bd0Map (K.map g)
  map_id j := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((K.map (𝟙 j)).app m).hom y) = Submodule.Quotient.mk y
    rw [K.map_id]; rfl
  map_comp g g' := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (((K.map (g ≫ g')).app m).hom y) =
      Submodule.Quotient.mk (((K.map g').app m).hom (((K.map g).app m).hom y))
    rw [K.map_comp]; rfl

/-- The diagram version of `a0Map`. -/
def a0Diag : postDiag K 0 ⟶ bd0Diag K where
  app j := a0Map (K.obj j)
  naturality j j' g := by
    ext m x : 3
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

/-- **The base quotient is killed by the maps that kill `H₀`.** -/
theorem bd0Diag_map_eq_zero {j j' : J} (g : j' ⟶ j)
    (hg : ∀ c : (moore (K.obj j')).homology 0, Hm (K.map g) 0 c = 0) : (bd0Diag K).map g = 0 := by
  ext m y : 3
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (Submodule.Quotient.mk (((K.map g).app m).hom x) : (bd0Q (K.obj j)).obj m) = 0
  refine (Submodule.Quotient.mk_eq_zero _).2 fun φ => ?_
  have h := hg (clsOf₀ _ (((K.obj j').map φ).hom x))
  rw [homologyMap_clsOf₀, ← clsOf₀_zero] at h
  obtain ⟨v, hv1, hv0⟩ := (clsOf₀_eq_iff _ _).1 h
  refine ⟨v, hv1, ?_⟩
  rw [hv0, sub_zero, app_map_apply]

end diagram

section holim

variable {J : Type u₁} [Category.{v₁} J] [Quiver.IsThin J] [IsCofiltered J]
  {K : J ⥤ SimplicialObject (ModuleCat.{w} R)}

/-- **The Postnikov base case.** -/
theorem holimM_postDiag_zero (hz : ProZero K 0) : MooreAcyclic ((holimM R J).obj (postDiag K 0)) := by
  have hQ : MooreAcyclic ((holimM R J).obj (bd0Diag K)) :=
    mooreAcyclic_of_strictProZero _ fun j => by
      obtain ⟨j', g, hg⟩ := hz j
      exact ⟨j', g, bd0Diag_map_eq_zero K g hg⟩
  exact holimM_acyclic_of_ses (a0Diag K) (fun j m => a0Map_surjective (K.obj j) m) hQ
    (holimM_acyclic_of_objectwise _ fun j => mooreAcyclic_kerS_a0Map (K.obj j))

/-- **The derived-limit theorem**: a diagram whose homology is pro-zero in every degree has a
Moore-acyclic module-valued homotopy limit. -/
theorem holimM_acyclic_of_proZero (hz : ∀ n, ProZero K n) : MooreAcyclic ((holimM R J).obj K) :=
  holimM_acyclic_of_postnikov fun n => by
    induction n with
    | zero => exact holimM_postDiag_zero (hz 0)
    | succ n ih => exact holimM_postDiag_succ ih (hz (n + 1))

end holim

end HolimTot

end StableAdams.EtaleHomotopyType
