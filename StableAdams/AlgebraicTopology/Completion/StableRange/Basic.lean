module

public import StableAdams.CategoryTheory.Monad.SplitResolutionOfAlgebra
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
public import Mathlib

@[expose] public section

/-!
# The algebra map `A_R (U G) → U G` as a linear map, its section and its kernel

For a simplicial `R`-module `G` with algebra structure `a : A_R (U G) ⟶ U G`
(`moduleAlgebra G`, `v ↦ Σ vₓ x`):

* `eps G : V (U G) ⟶ G` is the *linear* map `w ↦ Σ wₓ x` on the augmentation-ideal simplicial
  module `V (U G) = ker (R[U G] → R)` (`AffineFree.V`);
* `a_eq : a = transl ≫ U (eps G)`: under the basepoint translation `A_R (U G) ≅ U (V (U G))`
  (`AffineFree.transl` at the zero vertex) the algebra map *is* `eps`;
* `eta G : U G ⟶ U (V (U G))`, `x ↦ [x] - [0]` (unit of `A_R` followed by translation), a
  simplicial (non-linear) section: `eta ≫ U (eps G) = 𝟙`;
* `subObj`: simplicial submodules from stable families of submodules;
* `kerS G`: the simplicial submodule `ker (eps G) ⊆ V (U G)` (degreewise the square `I²` of the
  augmentation ideal of the group algebra, when `R` is the prime field).
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine

variable {R : Type u} [CommRing R]

/-! ### Simplicial submodules -/

section Sub

variable (G : SimplicialObject (ModuleCat.{u} R)) (S : ∀ n, Submodule R (G.obj n))
  (hS : ∀ {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m), x ∈ S m → (G.map θ).hom x ∈ S n)

/-- The simplicial submodule cut out by a stable family of submodules. -/
def subObj : SimplicialObject (ModuleCat.{u} R) where
  obj n := ModuleCat.of R (S n)
  map θ := ModuleCat.ofHom ((G.map θ).hom.restrict fun x hx => hS θ x hx)
  map_id n := by
    ext x
    change (G.map (𝟙 n)).hom x.1 = x.1
    rw [G.map_id]; rfl
  map_comp θ θ' := by
    ext x
    change (G.map (θ ≫ θ')).hom x.1 = (G.map θ').hom ((G.map θ).hom x.1)
    rw [G.map_comp]; rfl

/-- The inclusion of a simplicial submodule. -/
def subι : subObj G S hS ⟶ G where
  app n := ModuleCat.ofHom (S n).subtype
  naturality _ _ _ := rfl

@[simp] lemma subObj_map_val {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (subObj G S hS).obj m) :
    (((subObj G S hS).map θ).hom x).1 = (G.map θ).hom x.1 := rfl

@[simp] lemma subι_app {n : SimplexCategoryᵒᵖ} (x : (subObj G S hS).obj n) :
    ((subι G S hS).app n).hom x = x.1 := rfl

lemma subObj_δ_val {n : ℕ} (i : Fin (n + 2)) (x : (subObj G S hS) _⦋n + 1⦌) :
    (((subObj G S hS).δ i).hom x).1 = (G.δ i).hom x.1 := rfl

lemma subObj_σ_val {n : ℕ} (i : Fin (n + 1)) (x : (subObj G S hS) _⦋n⦌) :
    (((subObj G S hS).σ i).hom x).1 = (G.σ i).hom x.1 := rfl

end Sub

/-! ### The linear algebra map -/

section Eps

/-- `w ↦ Σ wₓ x` on the augmentation ideal, as a linear map. -/
def epsLin (S : Type u) [AddCommGroup S] [Module R S] : Vsub R S →ₗ[R] S where
  toFun w := evalSum w.1
  map_add' v w := evalSum_add v.1 w.1
  map_smul' c w := evalSum_smul c w.1

@[simp] lemma epsLin_apply {S : Type u} [AddCommGroup S] [Module R S] (w : Vsub R S) :
    epsLin S w = evalSum w.1 := rfl

variable (G : SimplicialObject (ModuleCat.{u} R))

/-- **The linear algebra map** `eps G : V (U G) ⟶ G`, `w ↦ Σ wₓ x`. -/
def eps : V R (U G) ⟶ G where
  app n := ModuleCat.ofHom (epsLin (G.obj n))
  naturality m n θ := by
    ext w
    exact evalSum_mapDomain (G.map θ).hom w.1

@[simp] lemma eps_app_apply {n : SimplexCategoryᵒᵖ} (w : (V R (U G)).obj n) :
    ((eps G).app n).hom w = evalSum (w : Vsub R (G.obj n)).1 := rfl

/-- Naturality of `eps` in maps of simplicial modules. -/
lemma eps_naturality {H : SimplicialObject (ModuleCat.{u} R)} (f : G ⟶ H) :
    Vmap R (Umap f) ≫ eps H = eps G ≫ f := by
  ext n w
  exact evalSum_mapDomain (f.app n).hom (w : Vsub R (G.obj n)).1

lemma evalSum_sub_single_zero {S : Type u} [AddCommGroup S] [Module R S] (w : S →₀ R) :
    evalSum (w - single (0 : S) (1 : R)) = evalSum w := by
  rw [sub_eq_add_neg, ← neg_one_smul R (single (0 : S) (1 : R)), evalSum_add,
    evalSum_smul, evalSum_single, smul_zero, smul_zero, add_zero]

/-- The totally degenerate simplex on the zero vertex is zero. -/
lemma pt_zero (n : SimplexCategoryᵒᵖ) : pt (U G) (zeroV G) n = (0 : G.obj n) :=
  map_zero (G.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).hom

/-- **The algebra map is `eps` after translation**: `a = transl ≫ U (eps G)`. -/
theorem a_eq : (moduleAlgebra G).a = (transl R (U G) (zeroV G)).hom ≫ Umap (eps G) := by
  ext n v
  have h := evalSum_sub_single_zero (R := R) (S := G.obj n) v.1
  rw [← pt_zero G n] at h
  exact h.symm

/-- The section `x ↦ [x] - [0]`. -/
def eta : U G ⟶ U (V R (U G)) :=
  (simplicialMonad R).η.app (U G) ≫ (transl R (U G) (zeroV G)).hom

lemma eta_app_val {n : SimplexCategoryᵒᵖ} (x : G.obj n) :
    ((eta G).app n x : Vsub R (G.obj n)).1 = single x 1 - single 0 1 := by
  change single x 1 - single (pt (U G) (zeroV G) n) 1 = _
  rw [pt_zero]

/-- **`eta` is a section of `eps`**. -/
theorem eta_eps : eta G ≫ Umap (eps G) = 𝟙 (U G) := by
  rw [eta, Category.assoc, ← a_eq]
  exact (moduleAlgebra G).unit

lemma eps_eta {n : SimplexCategoryᵒᵖ} (x : G.obj n) :
    ((eps G).app n).hom ((eta G).app n x) = x :=
  congrArg (fun t : U G ⟶ U G => t.app n x) (eta_eps G)

lemma eta_zero {n : SimplexCategoryᵒᵖ} : (eta G).app n (0 : G.obj n) = 0 := by
  apply Subtype.ext
  rw [eta_app_val, sub_self]
  rfl

lemma eta_map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m) :
    ((V R (U G)).map θ).hom ((eta G).app m x) = (eta G).app n ((G.map θ).hom x) :=
  (congrArg (fun t => t x) ((eta G).naturality θ)).symm

lemma eta_δ {n : ℕ} (i : Fin (n + 2)) (x : G _⦋n + 1⦌) :
    ((V R (U G)).δ i).hom ((eta G).app _ x) = (eta G).app _ ((G.δ i).hom x) :=
  eta_map G _ x

/-! ### The kernel -/

lemma kerS_stable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : (V R (U G)).obj m)
    (hx : x ∈ LinearMap.ker ((eps G).app m).hom) :
    ((V R (U G)).map θ).hom x ∈ LinearMap.ker ((eps G).app n).hom := by
  rw [LinearMap.mem_ker] at hx ⊢
  have := congrArg (fun φ => φ.hom x) ((eps G).naturality θ)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
  rw [this, hx, map_zero]

/-- **The kernel** `kerS G = ker (eps G) ⊆ V (U G)`, a simplicial `R`-module. -/
def kerS : SimplicialObject (ModuleCat.{u} R) :=
  subObj (V R (U G)) (fun n => LinearMap.ker ((eps G).app n).hom) (kerS_stable G)

/-- The inclusion `kerS G ⟶ V (U G)`. -/
def kerι : kerS G ⟶ V R (U G) := subι _ _ (kerS_stable G)

end Eps

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange
