module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.Product
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contractible factors: extra degeneracies and the regular-action nerve

* `EH H` (coskeletal, `n`-simplices `Fin (n+1) → H`) has the extra degeneracy `EHExtra`, which
  prepends `1`.
* The regular-action nerve `ptDiag (regData H)` is `E H` (`regToEH`, an isomorphism).
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SimplicialObject.Augmented AlgebraicTopology
  StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

universe u

/-! ### The coskeletal `E H` -/

section EH

variable (H : Type u)

/-- **The coskeletal `E H`**: `n`-simplices are the `(n+1)`-tuples of elements of `H`, operators by precomposition. -/
def EH : SSet.{u} where
  obj s := Fin (s.unop.len + 1) → H
  map α := TypeCat.ofHom fun v => v ∘ α.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `E H`, augmented to the point. -/
def EHAug : SSet.Augmented.{u} where
  left := EH H
  right := PUnit
  hom := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }

variable [One H]

/-- The extra degeneracy of `E H`: prepend the unit. -/
def EHExtra : ExtraDegeneracy (EHAug H) where
  s' := TypeCat.ofHom fun _ _ => 1
  s n := TypeCat.ofHom fun v => (Matrix.vecCons 1 v : Fin (n + 2) → H)
  s'_comp_ε := rfl
  s₀_comp_δ₁ := by
    ext v : 3
    funext j
    fin_cases j
    rfl
  s_comp_δ₀ n := by
    ext v : 3
    funext j
    rfl
  s_comp_δ n i := by
    ext v : 3
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change Matrix.vecCons 1 v ((SimplexCategory.δ i.succ).toOrderHom j.succ) =
        Matrix.vecCons 1 (v ∘ (SimplexCategory.δ i).toOrderHom) j.succ
      rw [show (SimplexCategory.δ i.succ).toOrderHom j.succ = ((SimplexCategory.δ i).toOrderHom j).succ from
        Fin.succ_succAbove_succ i j]
      exact Matrix.cons_val_succ _ _ _
  s_comp_σ n i := by
    ext v : 3
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change Matrix.vecCons 1 v ((SimplexCategory.σ i.succ).toOrderHom j.succ) =
        Matrix.vecCons 1 (v ∘ (SimplexCategory.σ i).toOrderHom) j.succ
      rw [show (SimplexCategory.σ i.succ).toOrderHom j.succ = ((SimplexCategory.σ i).toOrderHom j).succ from
        Fin.succ_predAbove_succ i j]
      exact Matrix.cons_val_succ _ _ _

end EH

/-! ### The regular-action nerve is `E H` -/

section reg

variable (H H' : Type) [Group H] [Group H']

/-- The constant simplicial set on `H` (literal objects). -/
abbrev constF : SimplexCategoryᵒᵖ ⥤ Type where
  obj _ := H
  map _ := 𝟙 H

/-- The regular right action of `H` on itself, constant in the simplicial direction. -/
def regData : SimpActData (constF H) H where
  act _ := regAct H
  equivariant _ _ _ := rfl

lemma mul_prefixProd_diff {r : ℕ} (v : Fin (r + 1) → H) (m : Fin (r + 1)) :
    v 0 * prefixProd (fun k : Fin r => (v k.castSucc)⁻¹ * v k.succ) m = v m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, ← mul_assoc, ih, mul_inv_cancel_left]

lemma prefixProd_map {H H' : Type} [Group H] [Group H'] (φ : H →* H') {r : ℕ} (g : Fin r → H)
    (m : Fin (r + 1)) : φ (prefixProd g m) = prefixProd (fun k => φ (g k)) m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, map_mul, ih]

/-- The comparison `(h, g₁, …, g_s) ↦ (h, h g₁, h g₁ g₂, …)`. -/
def regToEH : ptDiag (regData H) ⟶ EH H where
  app s := TypeCat.ofHom fun p => fun m => (p.1 : H) * prefixProd p.2 m
  naturality s t α := by
    ext p : 3
    funext m
    obtain ⟨h, g⟩ := p
    change ((h : H) * prefixProd g (α.unop.toOrderHom 0)) * prefixProd (nerveOp (regAct H) α.unop (h, g)).2 m =
      (h : H) * prefixProd g (α.unop.toOrderHom m)
    rw [prefixProd_nerveOp, mul_assoc, mul_inv_cancel_left]

instance isIso_regToEH : IsIso (regToEH H) := by
  have h : ∀ s, IsIso ((regToEH H).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' hp => ?_, fun v => ⟨(v 0, fun k => (v k.castSucc)⁻¹ * v k.succ),
      by funext m; exact mul_prefixProd_diff H v m⟩⟩
    obtain ⟨h, g⟩ := p
    obtain ⟨h', g'⟩ := p'
    have e : ∀ m, (h : H) * prefixProd g m = (h' : H) * prefixProd g' m := fun m => congrFun hp m
    have h0 : h = h' := by simpa using e 0
    subst h0
    refine Prod.ext rfl (funext fun k => ?_)
    have e' : ∀ m, prefixProd g m = prefixProd g' m := fun m => mul_left_cancel (e m)
    change g k = g' k
    have e1 := e' k.succ
    rw [prefixProd_succ, prefixProd_succ, e' k.castSucc] at e1
    exact mul_left_cancel e1
  exact NatIso.isIso_of_isIso_app _

variable {H H'}

variable (R : Type) [CommRing R]

end reg

end StableAdams.ArithmeticFractureSquare.PointNerve
