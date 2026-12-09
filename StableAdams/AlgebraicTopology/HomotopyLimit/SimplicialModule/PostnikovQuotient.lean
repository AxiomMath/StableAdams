module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.MooreFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial Postnikov quotients of simplicial modules

For a simplicial module `G` and `n : ℕ`, `truncSub G n m ⊆ G_m` consists of the simplices all of
whose faces of dimension `≤ n` vanish. It is closed under the simplicial operators, and the quotient
`postQ G n = G / truncSub G n` is the Moore–Postnikov section.

* `postq G n : G ⟶ postQ G n` and `postπ G n : postQ G (n+1) ⟶ postQ G n`, levelwise surjective,
  with `postq (n+1) ≫ postπ n = postq n`;
* `truncSub_eq_bot`, `postq_injective`: in degrees `m ≤ n` the quotient map is injective;
* `postMap`: functoriality in `G`; `postDiag K n`, `postDiagq`, `postDiagπ`: the diagram versions.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

variable {R : Type u} [Ring R]

section single

variable (G : SimplicialObject (ModuleCat.{w} R)) (n : ℕ)

/-- **The simplices whose faces of dimension `≤ n` vanish.** -/
def truncSub (m : SimplexCategoryᵒᵖ) : Submodule R (G.obj m) where
  carrier := {x | ∀ k : ℕ, k ≤ n → ∀ φ : m ⟶ op ⦋k⦌, (G.map φ).hom x = 0}
  add_mem' {x y} hx hy k hk φ := by rw [map_add, hx k hk φ, hy k hk φ, add_zero]
  zero_mem' _ _ _ := map_zero _
  smul_mem' c x hx k hk φ := by rw [map_smul, hx k hk φ, smul_zero]

lemma map_mem_truncSub {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') {x : G.obj m}
    (hx : x ∈ truncSub G n m) : (G.map θ).hom x ∈ truncSub G n m' := fun k hk φ => by
  change (G.map θ ≫ G.map φ).hom x = 0
  rw [← G.map_comp]
  exact hx k hk _

lemma truncSub_succ_le (m : SimplexCategoryᵒᵖ) : truncSub G (n + 1) m ≤ truncSub G n m :=
  fun _ hx k hk φ => hx k (by omega) φ

/-- In degrees `≤ n` nothing is truncated. -/
lemma truncSub_eq_bot {m : ℕ} (hm : m ≤ n) : truncSub G n (op ⦋m⦌) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have := hx m hm (𝟙 _)
  rw [G.map_id] at this
  exact (Submodule.mem_bot R).2 this

/-- **The Moore–Postnikov quotient.** -/
def postQ : SimplicialObject (ModuleCat.{w} R) where
  obj m := ModuleCat.of R (G.obj m ⧸ truncSub G n m)
  map θ := ModuleCat.ofHom ((truncSub G n _).mapQ (truncSub G n _) (G.map θ).hom
    fun _ hx => map_mem_truncSub G n θ hx)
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

/-- The quotient map. -/
def postq : G ⟶ postQ G n where
  app m := ModuleCat.ofHom (truncSub G n m).mkQ

lemma postq_apply {m : SimplexCategoryᵒᵖ} (x : G.obj m) :
    ((postq G n).app m).hom x = Submodule.Quotient.mk x := rfl

/-- The tower map. -/
def postπ : postQ G (n + 1) ⟶ postQ G n where
  app m := ModuleCat.ofHom ((truncSub G (n + 1) m).mapQ (truncSub G n m) LinearMap.id
    fun x hx => truncSub_succ_le G n m hx)
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

lemma postq_postπ : postq G (n + 1) ≫ postπ G n = postq G n := rfl

lemma postq_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((postq G n).app m).hom :=
  Submodule.Quotient.mk_surjective _

lemma postπ_surjective (m : SimplexCategoryᵒᵖ) : Function.Surjective ((postπ G n).app m).hom :=
  fun x => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk y, rfl⟩

/-- **In degrees `≤ n` the quotient map is injective.** -/
lemma postq_injective {m : ℕ} (hm : m ≤ n) : Function.Injective ((postq G n).app (op ⦋m⦌)).hom := by
  intro x y hxy
  have := (Submodule.Quotient.eq _).1 hxy
  rw [truncSub_eq_bot G n hm] at this
  exact sub_eq_zero.1 ((Submodule.mem_bot R).1 this)

end single

section functorial

variable {A B C : SimplicialObject (ModuleCat.{w} R)} (n : ℕ)

/-- **Functoriality of the Postnikov quotient.** -/
def postMap (f : A ⟶ B) : postQ A n ⟶ postQ B n where
  app m := ModuleCat.ofHom ((truncSub A n m).mapQ (truncSub B n m) (f.app m).hom
    fun x hx k hk φ => by
      change (f.app m ≫ B.map φ).hom x = 0
      rw [← f.naturality]
      change (f.app _).hom ((A.map φ).hom x) = 0
      rw [hx k hk φ, map_zero])
  naturality m m' θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((f.app m').hom ((A.map θ).hom y)) =
      Submodule.Quotient.mk ((B.map θ).hom ((f.app m).hom y))
    rw [app_map_apply]

lemma postMap_id : postMap n (𝟙 A) = 𝟙 _ := by
  ext m x : 3
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma postMap_comp (f : A ⟶ B) (g : B ⟶ C) : postMap n (f ≫ g) = postMap n f ≫ postMap n g := by
  ext m x : 3
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

lemma postq_naturality (f : A ⟶ B) : f ≫ postq B n = postq A n ≫ postMap n f := rfl

lemma postπ_naturality (f : A ⟶ B) : postMap (n + 1) f ≫ postπ B n = postπ A n ≫ postMap n f := by
  ext m x : 3
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

end functorial

section diagram

variable {J : Type u₁} [Category.{v₁} J] (K : J ⥤ SimplicialObject (ModuleCat.{w} R)) (n : ℕ)

/-- **The Postnikov quotient diagram.** -/
def postDiag : J ⥤ SimplicialObject (ModuleCat.{w} R) where
  obj j := postQ (K.obj j) n
  map g := postMap n (K.map g)
  map_id j := by rw [K.map_id, postMap_id]
  map_comp g g' := by rw [K.map_comp, postMap_comp]

/-- The diagram quotient map. -/
def postDiagq : K ⟶ postDiag K n where
  app j := postq (K.obj j) n
  naturality _ _ g := postq_naturality n (K.map g)

/-- The diagram tower map. -/
def postDiagπ : postDiag K (n + 1) ⟶ postDiag K n where
  app j := postπ (K.obj j) n
  naturality _ _ g := postπ_naturality n (K.map g)

lemma postDiagq_postDiagπ : postDiagq K (n + 1) ≫ postDiagπ K n = postDiagq K n := rfl

lemma postDiagπ_surjective (j : J) (m : SimplexCategoryᵒᵖ) :
    Function.Surjective (((postDiagπ K n).app j).app m).hom :=
  postπ_surjective (K.obj j) n m

end diagram

end HolimTot

end StableAdams.EtaleHomotopyType
