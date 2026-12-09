module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrism
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent string prisms: ordinal identities

The block maps `A_α : A_x → A_{xα}` are simplicial, `A_1 = 1`, `A_β A_α = A_{αβ}`, and
`Γ_{xα} ∘ (A_α × 1) = Γ_x ∘ (1 × Δ[α])` on `A_x × Δ[s]`. Consequently inner faces compose adjacent
arrows, outer faces discard end arrows, degeneracies insert the actual identities, and arbitrary ordinal
maps select and compose the indicated blocks; the zero-length prism is constant. `Γ` and `A_α` are
natural in enriched functors, commute with binary products and the empty product, and all identities are
preserved by precomposition with arbitrary parameter maps.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification.StrPrism

universe u

open SSet Binerve FreeChain

/-! ### Index computations for faces and degeneracies -/

variable {O : Type u} [EnrichedCategory SSet.{u} O]

/-! ### The general identities -/

section General

variable {r s : ℕ} (x : Fin (r + 1) → O)

/-- **`A_1 = 1`.** -/
theorem ABlock_id : (ABlock x (𝟙 ⦋r⦌) : AStr x ⟶ AStr x) = 𝟙 (AStr x) := by
  ext U a
  funext j
  exact strChain_map_succ x (q := U.unop.len) a j

/-- **`A_β A_α = A_{αβ}`** (the first `A_β` formed for the string `xα`). -/
theorem ABlock_comp {t : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) (β : ⦋t⦌ ⟶ ⦋s⦌) :
    ABlock x α ≫ ABlock (reStr x α) β = ABlock x (β ≫ α) := by
  ext U a
  funext j
  have e := Functor.congr_hom (strChain_block x α (q := U.unop.len) a)
    (homOfLE (β.toOrderHom.monotone (Fin.castSucc_le_succ j)))
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact e

/-- **The prism identity on `P`**: `P_{xα} ∘ (A_α × 1) = P_x ∘ (1 × Δ[α])`. -/
theorem PStr_block (α : ⦋s⦌ ⟶ ⦋r⦌) :
    (ABlock x α ▷ Δ[s]) ≫ PStr (reStr x α) = (AStr x ◁ SSet.stdSimplex.map α) ≫ PStr x := by
  ext U ⟨a, w⟩
  change (SimplexCategory.toCat.map (stdSimplex.objEquiv w)).toFunctor ⋙
      strChain (reStr x α) (blockFun x α (q := U.unop.len) a) =
    (SimplexCategory.toCat.map (stdSimplex.objEquiv w ≫ α)).toFunctor ⋙ strChain x a
  rw [strChain_block]
  rfl

/-- **The prism identity `Γ_{xα} ∘ (A_α × 1) = Γ_x ∘ (1 × Δ[α])`.** -/
theorem Gamma_block (α : ⦋s⦌ ⟶ ⦋r⦌) :
    (ABlock x α ▷ Δ[s]) ≫ Gamma (reStr x α) = (AStr x ◁ SSet.stdSimplex.map α) ≫ Gamma x := by
  unfold Gamma
  rw [← Category.assoc, PStr_block, Category.assoc]

end General

/-! ### Components of block maps -/

section Components

variable {r s q : ℕ} (x : Fin (r + 1) → O) (α : ⦋s⦌ ⟶ ⦋r⦌) (a : (AStr x).obj (op ⦋q⦌))

/-- The objects `x_m` of the level category `C_q`, as a function of the index. -/
abbrev lo (q : ℕ) (x : Fin (r + 1) → O) (m : Fin (r + 1)) : Lvl O q := ⟨x m⟩

end Components

/-! ### Faces and degeneracies -/

/-! ### Naturality in enriched functors -/

section Natural

variable {O' : Type u} [EnrichedCategory SSet.{u} O'] (H : EnrichedFunctor SSet.{u} O O')

/-- The image string `H x = (H x_0, …, H x_r)`. -/
abbrev mapStr {r : ℕ} (x : Fin (r + 1) → O) : Fin (r + 1) → O' := fun i => H.obj (x i)

variable {r : ℕ} (x : Fin (r + 1) → O)

/-- **`A_H : A_x → A_{Hx}`**: apply `H` to every arrow. -/
def AMap : AStr x ⟶ AStr (mapStr H x) where
  app U := ↾fun a k => (H.map (x k.castSucc) (x k.succ)).app U (a k)
  naturality U V θ := by
    ext a
    funext k
    exact NatTrans.naturality_apply (H.map (x k.castSucc) (x k.succ)) θ (a k)

lemma strChain_lvlFun {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) :
    strChain x a ⋙ lvlFun H q = strChain (mapStr H x) ((AMap H x).app _ a) := by
  refine ComposableArrows.ext (fun _ => rfl) fun k hk => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  change (lvlFun H q).map ((strChain x a).map' k (k + 1)) = (strChain (mapStr H x) ((AMap H x).app _ a)).map' k (k + 1)
  unfold strChain
  erw [ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k hk, ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ k hk]
  rfl

/-- **`P` is natural in enriched functors.** -/
theorem PStr_natural : PStr x ≫ DMap H = (AMap H x ▷ Δ[r]) ≫ PStr (mapStr H x) := by
  ext U ⟨a, w⟩
  change ((SimplexCategory.toCat.map (stdSimplex.objEquiv w)).toFunctor ⋙ strChain x (q := U.unop.len) a) ⋙
      lvlFun H _ = (SimplexCategory.toCat.map (stdSimplex.objEquiv w)).toFunctor ⋙
      strChain (mapStr H x) ((AMap H x).app _ a)
  rw [← strChain_lvlFun]
  rfl

/-- **`Γ` is natural in enriched functors**: `N_hc(H) ∘ Γ_x = Γ_{Hx} ∘ (A_H × 1)`. -/
theorem Gamma_natural : Gamma x ≫ DiscreteHc.hcMap H = (AMap H x ▷ Δ[r]) ≫ Gamma (mapStr H x) := by
  unfold Gamma
  rw [Category.assoc, eta_natural, ← Category.assoc, PStr_natural, Category.assoc]

/-- **Block maps are natural in enriched functors.** -/
theorem ABlock_natural {s : ℕ} (α : ⦋s⦌ ⟶ ⦋r⦌) :
    ABlock x α ≫ AMap H (reStr x α) = AMap H x ≫ ABlock (mapStr H x) α := by
  ext U a
  funext j
  have e := Functor.congr_hom (strChain_lvlFun H x (q := U.unop.len) a)
    (homOfLE (α.toOrderHom.monotone (Fin.castSucc_le_succ j)))
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at e
  exact e

end Natural

/-! ### Finite products -/

/-! ### Zero-length strings -/

section Zero

variable (x : Fin 1 → O)

lemma strChain_zero {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) :
    strChain x a = (Functor.const _).obj (⟨x 0⟩ : Lvl O q) :=
  ComposableArrows.ext (fun i => by rw [Subsingleton.elim i 0]; rfl) fun _ hm => absurd hm (Nat.not_lt_zero _)

lemma pFun_zero {q : ℕ} (a : (AStr x).obj (op ⦋q⦌)) (v : ⦋q⦌ ⟶ ⦋0⦌) : pFun x a v = constChain (x 0) q := by
  unfold pFun
  rw [strChain_zero]
  rfl

/-- **The zero-length prism is constant at `x_0`**: `Γ_x(a, v)` is the constant identity simplex. -/
theorem Gamma_zero (U : SimplexCategoryᵒᵖ) (a : (AStr x).obj U) (v : (Δ[0] : SSet.{u}).obj U) :
    (Gamma x).app U (a, v) = constSimplex (x 0) U.unop.len := by
  rw [Gamma_app, pFun_zero]
  exact eta_constChain (x 0) U

end Zero

end StableAdams.SectionedFibrationClassification.StrPrism
