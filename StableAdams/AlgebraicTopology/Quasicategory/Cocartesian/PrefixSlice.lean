module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Prefix slices, the comparison map `c_e`, and the coCartesian horn criterion

For a `k`-simplex `a : Δ[k] → E`, the prefix slice `E_{a/}` has `q`-simplices the maps
`σ : Δ[q + k + 1] → E` whose first `k + 1` vertices restrict to `a`; an ordinal map `α : [q'] → [q]`
acts by precomposition with `id ⋆ α`, which fixes `0, …, k` and sends `k + 1 + t` to `k + 1 + α t`.
For `p : E → S` and an edge `e : x → y`, `c_e : E_{e/} → E_{x/} ×_{S_{p(x)/}} S_{p(e)/}` forgets the
vertex `y` in the first component and applies `p` in the second, landing in the literal degreewise
pullback. The edge `e` is `p`-coCartesian when `c_e` has the right lifting property against all
monomorphisms; this holds exactly when every relative `Λ^0[n]` problem, `n ≥ 2`, with edge `01 = e`
has a filler over the given base simplex.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace PrefixSlice

universe u

open SSet SSet.stdSimplex

variable {k q q' q'' : ℕ}

/-! ### The ordinal maps `id ⋆ α` -/

/-- The prefix inclusion `[k] → [q + k + 1]`. -/
def preI (k q : ℕ) : ⦋k⦌ ⟶ ⦋q + k + 1⦌ :=
  Hom.mk ⟨fun i => ⟨i, by have := i.2; simp only [len_mk] at this ⊢; omega⟩,
    fun i i' h => show i.val ≤ i'.val from h⟩

/-- The underlying function of `id ⋆ α`. -/
def pjFun (k : ℕ) (α : Fin (q' + 1) → Fin (q + 1)) (v : Fin (q' + k + 1 + 1)) : Fin (q + k + 1 + 1) :=
  if h : v.val < k + 1 then ⟨v, by omega⟩ else ⟨k + 1 + α ⟨v - (k + 1), by omega⟩, by omega⟩

lemma pjFun_val_lt (k : ℕ) (α : Fin (q' + 1) → Fin (q + 1)) (v : Fin (q' + k + 1 + 1)) (h : v.val < k + 1) :
    (pjFun k α v).val = v.val := by simp [pjFun, h]

lemma pjFun_val_ge (k : ℕ) (α : Fin (q' + 1) → Fin (q + 1)) (v : Fin (q' + k + 1 + 1)) (h : ¬ v.val < k + 1) :
    (pjFun k α v).val = k + 1 + (α ⟨v - (k + 1), by omega⟩).val := by simp [pjFun, h]

lemma pjFun_monotone (k : ℕ) {α : Fin (q' + 1) → Fin (q + 1)} (hα : Monotone α) : Monotone (pjFun k α) := by
  intro v w hvw
  have hvw' : v.val ≤ w.val := hvw
  show (pjFun k α v).val ≤ (pjFun k α w).val
  by_cases h1 : v.val < k + 1 <;> by_cases h2 : w.val < k + 1
  · rw [pjFun_val_lt _ _ _ h1, pjFun_val_lt _ _ _ h2]; exact hvw'
  · rw [pjFun_val_lt _ _ _ h1, pjFun_val_ge _ _ _ h2]; omega
  · omega
  · rw [pjFun_val_ge _ _ _ h1, pjFun_val_ge _ _ _ h2]
    have := hα (show (⟨v - (k + 1), by omega⟩ : Fin (q' + 1)) ≤ ⟨w - (k + 1), by omega⟩ from
      show v.val - (k + 1) ≤ w.val - (k + 1) by omega)
    have : (α ⟨v - (k + 1), by omega⟩).val ≤ (α ⟨w - (k + 1), by omega⟩).val := this
    omega

lemma pjFun_comp (k : ℕ) (α : Fin (q'' + 1) → Fin (q' + 1)) (β : Fin (q' + 1) → Fin (q + 1))
    (v : Fin (q'' + k + 1 + 1)) : pjFun k β (pjFun k α v) = pjFun k (β ∘ α) v := by
  unfold pjFun
  by_cases h : v.val < k + 1
  · simp [h]
  · simp [h]; rw [dite_eq_right (by omega)]

lemma pjFun_id (k : ℕ) (v : Fin (q + k + 1 + 1)) : pjFun k id v = v := by
  unfold pjFun
  by_cases h : v.val < k + 1
  · simp [h]
  · apply Fin.ext; simp [h]; omega

/-- `id ⋆ α : [q' + k + 1] → [q + k + 1]`. -/
def pjHom (k : ℕ) (α : ⦋q'⦌ ⟶ ⦋q⦌) : ⦋q' + k + 1⦌ ⟶ ⦋q + k + 1⦌ :=
  Hom.mk ⟨pjFun k α.toOrderHom, pjFun_monotone k α.toOrderHom.monotone⟩

lemma pjHom_comp (k : ℕ) (α : ⦋q''⦌ ⟶ ⦋q'⦌) (β : ⦋q'⦌ ⟶ ⦋q⦌) :
    pjHom k α ≫ pjHom k β = pjHom k (α ≫ β) := by
  ext v : 3
  exact pjFun_comp k _ _ v

lemma pjHom_id (k : ℕ) : pjHom k (𝟙 ⦋q⦌) = 𝟙 _ := by
  ext v : 3
  exact pjFun_id k v

lemma preI_pjHom (k : ℕ) (α : ⦋q'⦌ ⟶ ⦋q⦌) : preI k q' ≫ pjHom k α = preI k q := by
  ext i : 3
  apply Fin.ext
  exact pjFun_val_lt _ _ _ (by have := i.2; simp only [len_mk] at this; exact this)

lemma pjHom_zero_δ (α : ⦋q'⦌ ⟶ ⦋q⦌) :
    pjHom 0 α ≫ SimplexCategory.δ 1 = SimplexCategory.δ 1 ≫ pjHom 1 α := by
  ext v : 3
  change Fin.succAbove 1 (pjFun 0 α.toOrderHom v) = pjFun 1 α.toOrderHom (Fin.succAbove 1 v)
  apply Fin.ext
  unfold pjFun
  by_cases h : v.val = 0
  · simp [h, Fin.succAbove, Fin.lt_def]
  · have h1 : ¬ v.val < 1 := by omega
    simp [h1, Fin.succAbove, Fin.lt_def]
    rw [dite_eq_right (show ¬ v = 0 from fun e => h (by simp [e]))]
    simp only
    omega

/-- Suffix faces: `id ⋆ δᵢ = δ_{i + 2}` on `[1] ⋆ [q']`. -/
lemma pjHom_one_δ (i : Fin (q' + 2)) : pjHom 1 (SimplexCategory.δ i) = SimplexCategory.δ i.succ.succ := by
  ext v : 3
  change pjFun 1 (Fin.succAbove i) v = Fin.succAbove i.succ.succ v
  apply Fin.ext
  unfold pjFun
  by_cases h : v.val < 2
  · have : v.castSucc < i.succ.succ := by rw [Fin.lt_def]; simp; omega
    simp [h, Fin.succAbove_of_castSucc_lt _ _ this]
  · simp only [h, dite_false]
    by_cases h' : v.val - 2 < i.val
    · have e1 : (⟨v - 2, by have := v.2; simp only [len_mk] at this; omega⟩ : Fin (q' + 1)).castSucc < i := by rw [Fin.lt_def]; simpa using h'
      have e2 : v.castSucc < i.succ.succ := by rw [Fin.lt_def]; simp; omega
      rw [Fin.succAbove_of_castSucc_lt _ _ e1, Fin.succAbove_of_castSucc_lt _ _ e2]
      simp; omega
    · have e1 : i ≤ (⟨v - 2, by have := v.2; simp only [len_mk] at this; omega⟩ : Fin (q' + 1)).castSucc := by rw [Fin.le_def]; simp; omega
      have e2 : i.succ.succ ≤ v.castSucc := by rw [Fin.le_def]; simp; omega
      rw [Fin.succAbove_of_le_castSucc _ _ e1, Fin.succAbove_of_le_castSucc _ _ e2]
      simp; omega

lemma preI_zero_δ (q : ℕ) : preI 0 q ≫ SimplexCategory.δ 1 = SimplexCategory.δ 1 ≫ preI 1 q := by
  ext i : 3
  fin_cases i
  rfl

/-! ### The prefix slice -/

variable {E S : SSet.{u}}

/-- **The prefix slice `E_{a/}`**: `q`-simplices are maps `Δ[q + k + 1] → E` restricting to `a` on
the first `k + 1` vertices; operators precompose with `id ⋆ α`. -/
def slice (a : (Δ[k] : SSet.{u}) ⟶ E) : SSet.{u} where
  obj U := {σ : (Δ[U.unop.len + k + 1] : SSet.{u}) ⟶ E // stdSimplex.map (preI k U.unop.len) ≫ σ = a}
  map {U V} φ := ↾fun σ => ⟨stdSimplex.map (pjHom k φ.unop) ≫ σ.1, by
    rw [← Category.assoc, ← Functor.map_comp, preI_pjHom, σ.2]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    change stdSimplex.map (pjHom k (𝟙 _)) ≫ σ.1 = σ.1
    rw [pjHom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    change stdSimplex.map (pjHom k (ψ.unop ≫ φ.unop)) ≫ σ.1 =
      stdSimplex.map (pjHom k ψ.unop) ≫ stdSimplex.map (pjHom k φ.unop) ≫ σ.1
    rw [← pjHom_comp, Functor.map_comp, Category.assoc]

lemma slice_map_val (a : (Δ[k] : SSet.{u}) ⟶ E) {U V : SimplexCategoryᵒᵖ} (φ : U ⟶ V)
    (σ : (slice a).obj U) : ((slice a).map φ σ).1 = stdSimplex.map (pjHom k φ.unop) ≫ σ.1 := rfl

/-- Postcomposition `E_{a/} → S_{a'/}` for `a ≫ p = a'`. -/
def post (a : (Δ[k] : SSet.{u}) ⟶ E) (p : E ⟶ S) {a' : (Δ[k] : SSet.{u}) ⟶ S} (h : a ≫ p = a') :
    slice a ⟶ slice a' where
  app _ := ↾fun σ => ⟨σ.1 ≫ p, by rw [← Category.assoc, σ.2, h]⟩
  naturality _ _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    exact Category.assoc _ _ _

/-- Forgetting the vertex `1`: `E_{e/} → E_{x/}` for `δ₁ e = x`. -/
def forget (e : (Δ[1] : SSet.{u}) ⟶ E) {x : (Δ[0] : SSet.{u}) ⟶ E} (hx : stdSimplex.δ 1 ≫ e = x) :
    slice e ⟶ slice x where
  app U := ↾fun σ => ⟨stdSimplex.δ 1 ≫ σ.1, by
    change stdSimplex.map (preI 0 U.unop.len) ≫ stdSimplex.map (SimplexCategory.δ 1) ≫ σ.1 = _
    rw [← Category.assoc, ← Functor.map_comp, preI_zero_δ, Functor.map_comp, Category.assoc, σ.2]
    exact hx⟩
  naturality U V φ := by
    refine ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_
    change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (pjHom 1 φ.unop) ≫ σ.1 =
      stdSimplex.map (pjHom 0 φ.unop) ≫ stdSimplex.map (SimplexCategory.δ 1) ≫ σ.1
    rw [← Category.assoc, ← Functor.map_comp, ← pjHom_zero_δ, Functor.map_comp, Category.assoc]

/-! ### The comparison map `c_e` -/

variable (p : E ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ E)

/-- The source vertex `x = δ₁ e`. -/
abbrev src : (Δ[0] : SSet.{u}) ⟶ E := stdSimplex.δ 1 ≫ e

/-- **The degreewise pullback `E_{x/} ×_{S_{p(x)/}} S_{p(e)/}`.** -/
def cTarget : SSet.{u} where
  obj U := {st : (slice (src e)).obj U × (slice (e ≫ p)).obj U // st.1.1 ≫ p = stdSimplex.δ 1 ≫ st.2.1}
  map {U V} φ := ↾fun st => ⟨((slice _).map φ st.1.1, (slice _).map φ st.1.2), by
    change (stdSimplex.map (pjHom 0 φ.unop) ≫ st.1.1.1) ≫ p =
      stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (pjHom 1 φ.unop) ≫ st.1.2.1
    rw [Category.assoc, st.2, ← Category.assoc, ← Category.assoc]
    congr 1
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _ ≫ stdSimplex.map _
    rw [← Functor.map_comp, ← Functor.map_comp, pjHom_zero_δ]⟩
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun st => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun f => f st.1.1) ((slice _).map_id U)
    · exact congrArg (fun f => f st.1.2) ((slice _).map_id U)
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun st => Subtype.ext (Prod.ext ?_ ?_)
    · exact congrArg (fun f => f st.1.1) ((slice _).map_comp φ ψ)
    · exact congrArg (fun f => f st.1.2) ((slice _).map_comp φ ψ)

/-- The map into the pullback from a compatible pair. -/
def cLift {X : SSet.{u}} (f : X ⟶ slice (src e)) (g : X ⟶ slice (e ≫ p))
    (w : f ≫ post (src e) p (Category.assoc _ _ _) = g ≫ forget (e ≫ p) (x := src (e ≫ p)) rfl) :
    X ⟶ cTarget p e where
  app U := ↾fun x => ⟨(f.app U x, g.app U x), congrArg (fun F => (F.app U x).1) w⟩
  naturality U V φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change f.app V (X.map φ x) = (slice (src e)).map φ (f.app U x)
      exact NatTrans.naturality_apply f φ x
    · change g.app V (X.map φ x) = (slice (e ≫ p)).map φ (g.app U x)
      exact NatTrans.naturality_apply g φ x

/-- **The comparison map `c_e : E_{e/} → E_{x/} ×_{S_{p(x)/}} S_{p(e)/}`**: forget `y`, apply `p`. -/
def cMap : slice e ⟶ cTarget p e :=
  cLift p e (forget e rfl) (post e p rfl) (by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun σ => Subtype.ext ?_)
    exact Category.assoc _ _ _)

/-- **The coCartesian predicate**: `c_e` has the right lifting property against all
monomorphisms. -/
def IsCoCartesian : Prop := (monomorphisms SSet.{u}).rlp (cMap p e)

end PrefixSlice

end StableAdams.SectionedFibrationClassification
