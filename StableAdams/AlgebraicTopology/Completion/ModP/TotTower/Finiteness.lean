module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Tower.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degreewise finiteness of the truncated totalizations of a finite affine resolution

A simplicial set is *degreewise finite* when each of its sets of `n`-simplices is finite.

* `hom_ext_of_hasDimensionLT`: maps out of a simplicial set of dimension `< d` agree as soon as
  they agree in degrees `< d`;
* `finite_hom_of_finite`: there are finitely many maps from a finite simplicial set to a
  degreewise finite one;
* `finite_A`: `A_R Y` is finite for finite `R` and `Y`;
* `finite_resolution_obj`: every term `A_R^{n+1} X` of the affine resolution of a degreewise
  finite `X` over a finite ring is degreewise finite;
* **`finite_totS`**: `Tot_s Z` is degreewise finite when `Z^0, …, Z^s` are.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.MonadResolution

/-! ### Maps out of finite simplicial sets -/

lemma hom_ext_of_hasDimensionLT {K Y : SSet.{u}} (d : ℕ) [K.HasDimensionLT d] (f g : K ⟶ Y)
    (h : ∀ m < d, f.app (op ⦋m⦌) = g.app (op ⦋m⦌)) : f = g := by
  ext ⟨n⟩ x
  induction n using SimplexCategory.rec with
  | _ n =>
  obtain ⟨m, φ, _, y, rfl⟩ := K.exists_nonDegenerate x
  have hm : m < d := K.dim_lt_of_nonDegenerate y d
  have e₁ := ConcreteCategory.congr_hom (f.naturality φ.op) y.1
  have e₂ := ConcreteCategory.congr_hom (g.naturality φ.op) y.1
  simp only [ConcreteCategory.comp_apply] at e₁ e₂
  change f.app _ (K.map φ.op y.1) = g.app _ (K.map φ.op y.1)
  rw [e₁, e₂, h m hm]

/-- **There are finitely many maps from a finite simplicial set to a degreewise finite one.** -/
theorem finite_hom_of_finite (K Y : SSet.{u}) [K.Finite] [∀ m : ℕ, Finite (Y _⦋m⦌)] :
    Finite (K ⟶ Y) := by
  obtain ⟨d, hd⟩ := K.hasDimensionLT_of_finite
  let F : (K ⟶ Y) → ∀ m : Fin d, K _⦋m.val⦌ → Y _⦋m.val⦌ := fun f m => f.app (op ⦋m.val⦌)
  refine Finite.of_injective F fun f g hfg => hom_ext_of_hasDimensionLT d f g fun m hm => ?_
  have := congrFun hfg ⟨m, hm⟩
  ext x
  exact congrFun this x

/-! ### The affine resolution -/

lemma finite_A (R : Type u) [CommRing R] [Finite R] (Y : Type u) [Finite Y] : Finite (A R Y) := by
  have : Finite (Y →₀ R) := Finite.of_injective (fun a : Y →₀ R => (a : Y → R)) DFunLike.coe_injective
  exact Subtype.finite

/-- **The affine resolution of a degreewise finite simplicial set is degreewise finite.** -/
theorem finite_resolution_obj (R : Type u) [CommRing R] [Finite R] (X : SSet.{u})
    [hX : ∀ m : ℕ, Finite (X _⦋m⦌)] (n : SimplexCategory) (m : ℕ) :
    Finite (((resolution (simplicialMonad R) X).obj n) _⦋m⦌) := by
  change Finite ((pw (simplicialMonad R) (n.len + 1) X) _⦋m⦌)
  generalize n.len + 1 = k
  induction k with
  | zero => exact hX m
  | succ k ih => exact @finite_A R _ _ ((pw (simplicialMonad R) k X) _⦋m⦌) ih

/-! ### Truncated totalizations -/

/-- **`Tot_s Z` is degreewise finite when `Z^0, …, Z^s` are.** -/
theorem finite_totS (Z : CosimplicialObject SSet.{u}) (s : ℕ)
    (hZ : ∀ n : SimplexCategory, n.len ≤ s → ∀ m : ℕ, Finite ((Z.obj n) _⦋m⦌)) (r : ℕ) :
    Finite (((TotS s).obj Z) _⦋r⦌) := by
  change Finite ((degLE s).ι ⋙ cyl.obj ⦋r⦌ ⟶ (degLE s).ι ⋙ Z)
  have hfin : ∀ i : Fin (s + 1), Finite ((cyl.obj ⦋r⦌).obj ⦋i.val⦌ ⟶ Z.obj ⦋i.val⦌) := fun i => by
    have : ∀ m : ℕ, Finite ((Z.obj ⦋i.val⦌) _⦋m⦌) := hZ ⦋i.val⦌ (Nat.lt_succ_iff.1 i.2)
    have : ((cyl.obj ⦋r⦌).obj ⦋i.val⦌).Finite := by
      change (Δ[r] ⊗ Δ[i.val] : SSet.{u}).Finite
      infer_instance
    exact finite_hom_of_finite _ _
  let F : ((degLE s).ι ⋙ cyl.obj ⦋r⦌ ⟶ (degLE s).ι ⋙ Z) →
      ∀ i : Fin (s + 1), (cyl.obj ⦋r⦌).obj ⦋i.val⦌ ⟶ Z.obj ⦋i.val⦌ :=
    fun z i => z.app ⟨⦋i.val⦌, Nat.lt_succ_iff.1 i.2⟩
  refine Finite.of_injective F fun z z' h => NatTrans.ext (funext fun y => ?_)
  exact congrFun h ⟨y.obj.len, Nat.lt_succ_iff.2 y.property⟩

end StableAdams.ArithmeticFractureSquare.ModP
