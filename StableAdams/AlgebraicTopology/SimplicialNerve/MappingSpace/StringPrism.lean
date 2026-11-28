module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.ComparisonMap
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent string prisms: conventions

For a simplicial category `C` (objects `O : Type u`, `SSet.{u}`-enriched) and a finite object string
`x = (x_0, …, x_r)`:

* `AStr x = A_x = ∏_{k} C(x_{k-1}, x_k)`, the degreewise product (for `r = 0` the one-point
  simplicial set);
* `strChain x a`, for `a ∈ (A_x)_q`, the string `x_0 →a_1 ⋯ →a_r x_r` in the level category `C_q`;
* `PStr x : A_x × Δ[r] → D(C)`, `P_x(a, v)` the diagonal-nerve simplex with objects
  `x_{v(0)}, …, x_{v(q)}` whose `j`th arrow is the block composite `a_{v(j-1)+1}, …, a_{v(j)}`
  (identity for an empty block);
* `Gamma x = η_C ∘ P_x : A_x × Δ[r] → N_hc C`;
* for an ordinal map `α : [s] → [r]`, the string `xα = reStr x α` and the block map
  `ABlock x α : A_x → A_{xα}`, replacing each interval `(α(j-1), α(j)]` by its composite.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification.StrPrism

universe u

open SSet Binerve FreeChain

variable {O : Type u} [EnrichedCategory SSet.{u} O]

/-- The hom simplicial set `C(a, b)`. -/
abbrev Hm (a b : O) : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) a b

/-- **The parameter object `A_x = ∏_{k=1}^r C(x_{k-1}, x_k)`** (degreewise product; the arrow `k : Fin r`
goes from `x_k` to `x_{k+1}`). For `r = 0` it is the one-point simplicial set. -/
def AStr {r : ℕ} (x : Fin (r + 1) → O) : SSet.{u} where
  obj U := ∀ k : Fin r, (Hm (x k.castSucc) (x k.succ)).obj U
  map θ := ↾fun a k => (Hm (x k.castSucc) (x k.succ)).map θ (a k)
  map_id U := by
    ext a k
    exact Functor.map_id_apply (Hm _ _) U (a k)
  map_comp θ θ' := by
    ext a k
    exact Functor.map_comp_apply (Hm _ _) θ θ' (a k)

lemma AStr_map_apply {r : ℕ} (x : Fin (r + 1) → O) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V)
    (a : (AStr x).obj U) (k : Fin r) :
    (AStr x).map θ a k = (Hm (x k.castSucc) (x k.succ)).map θ (a k) := rfl

/-- **The string `x_0 →a_1 ⋯ →a_r x_r`** of a `q`-simplex of `A_x`, in the level category `C_q`. -/
noncomputable def strChain {r q : ℕ} (x : Fin (r + 1) → O) (a : (AStr x).obj (op ⦋q⦌)) :
    ComposableArrows (Lvl O q) r :=
  ComposableArrows.mkOfObjOfMapSucc (fun i => (⟨x i⟩ : Lvl O q)) a

lemma strChain_obj {r q : ℕ} (x : Fin (r + 1) → O) (a : (AStr x).obj (op ⦋q⦌)) (i : Fin (r + 1)) :
    (strChain x a).obj i = ⟨x i⟩ := rfl

/-- The arrow of the string at a gap is the original arrow. -/
lemma strChain_map_succ {r q : ℕ} (x : Fin (r + 1) → O) (a : (AStr x).obj (op ⦋q⦌)) (k : Fin r) :
    (strChain x a).map (homOfLE (Fin.castSucc_le_succ k)) = a k :=
  ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k.val k.isLt

/-- **Simplicial restriction of strings**: restricting every arrow along `θ`. -/
lemma strChain_lvlMap {r q q' : ℕ} (x : Fin (r + 1) → O) (θ : ⦋q'⦌ ⟶ ⦋q⦌) (a : (AStr x).obj (op ⦋q⦌)) :
    strChain x a ⋙ lvlMap θ = strChain x ((AStr x).map θ.op a) := by
  refine ComposableArrows.ext (fun _ => rfl) fun k hk => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (lvlMap θ).map ((strChain x a).map' k (k + 1)) = (strChain x ((AStr x).map θ.op a)).map' k (k + 1)
  unfold strChain
  erw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k hk, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k hk]
  rfl

/-- The string `x α = (x_{α(0)}, …, x_{α(s)})`. -/
abbrev reStr {r s : ℕ} (x : Fin (r + 1) → O) (α : ⦋s⦌ ⟶ ⦋r⦌) : Fin (s + 1) → O :=
  fun i => x (α.toOrderHom i)

/-! ### The universal map `P_x` and the prism `Γ_x` -/

section Prism

variable {r : ℕ} (x : Fin (r + 1) → O)

/-- The chain `P_x(a, v)`: objects `x_{v(0)}, …, x_{v(q)}`, `j`th arrow the block composite. -/
noncomputable def pFun {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) (v : ⦋q⦌ ⟶ ⦋r⦌) : ComposableArrows (Lvl O q) q :=
  (SimplexCategory.toCat.map v).toFunctor ⋙ strChain x a

lemma pFun_map {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) (v : ⦋q⦌ ⟶ ⦋r⦌) {i j : Fin (q + 1)} (h : i ≤ j) :
    (pFun x a v).map (homOfLE h) = (strChain x a).map (homOfLE (v.toOrderHom.monotone h)) := rfl

lemma pFun_natural {q q' : ℕ} (θ : ⦋q'⦌ ⟶ ⦋q⦌) (a : (AStr x).obj (op ⦋q⦌)) (v : ⦋q⦌ ⟶ ⦋r⦌) :
    pFun x ((AStr x).map θ.op a) (θ ≫ v) = (D O).map θ.op (pFun x a v) := by
  unfold pFun
  rw [← strChain_lvlMap]
  rfl

/-- **The universal map `P_x : A_x × Δ[r] → D(C)`.** -/
noncomputable def PStr : AStr x ⊗ Δ[r] ⟶ D O where
  app U := ↾fun av => pFun x (q := U.unop.len) av.1 (stdSimplex.objEquiv av.2)
  naturality U V θ := by
    ext ⟨a, v⟩
    exact pFun_natural x θ.unop a (stdSimplex.objEquiv v)

lemma PStr_app {U : SimplexCategoryᵒᵖ} (a : (AStr x).obj U) (v : (Δ[r] : SSet.{u}).obj U) :
    (PStr x).app U (a, v) = pFun x (q := U.unop.len) a (stdSimplex.objEquiv v) := rfl

/-- **The universal string prism `Γ_x = η_C ∘ P_x : A_x × Δ[r] → N_hc C`.** -/
noncomputable def Gamma : AStr x ⊗ Δ[r] ⟶ hcNerve.{u, u} O := PStr x ≫ eta

lemma Gamma_app {U : SimplexCategoryᵒᵖ} (a : (AStr x).obj U) (v : (Δ[r] : SSet.{u}).obj U) :
    (Gamma x).app U (a, v) = eta.app U (pFun x (q := U.unop.len) a (stdSimplex.objEquiv v)) := rfl

end Prism

/-! ### Block maps -/

section Block

variable {r s : ℕ} (x : Fin (r + 1) → O) (α : ⦋s⦌ ⟶ ⦋r⦌)

/-- The block composites of a simplex: the `j`th entry is the composite over `(α(j-1), α(j)]`. -/
noncomputable def blockFun {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) : (AStr (reStr x α)).obj (op ⦋q⦌) :=
  fun j => (strChain x a).map (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ j)))

/-- **The block map `A_α : A_x → A_{xα}`.** -/
noncomputable def ABlock : AStr x ⟶ AStr (reStr x α) where
  app U := ↾fun a => blockFun x α (q := U.unop.len) a
  naturality U V θ := by
    ext a
    funext j
    have h := Functor.congr_hom (strChain_lvlMap x (q := U.unop.len) θ.unop a)
      (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ j)))
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h.symm

lemma ABlock_app {U : SimplexCategoryᵒᵖ} (a : (AStr x).obj U) (j : Fin s) :
    (ABlock x α).app U a j = (strChain x (q := U.unop.len) a).map
      (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ j))) := rfl

/-- **Block strings**: the string of `A_α(a)` is the reindexing `α^*` of the string of `a`. -/
lemma strChain_block {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) :
    strChain (reStr x α) (blockFun x α a) = (SimplexCategory.toCat.map α).toFunctor ⋙ strChain x a := by
  refine ComposableArrows.ext (fun _ => rfl) fun j hj => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (strChain (reStr x α) (blockFun x α a)).map' j (j + 1) = _
  unfold strChain
  erw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ j hj]
  rfl

end Block

end StableAdams.SectionedFibrationClassification.StrPrism
