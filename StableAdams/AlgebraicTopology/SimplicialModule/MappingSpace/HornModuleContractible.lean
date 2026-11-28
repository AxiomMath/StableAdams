module

public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.StageSquare
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The horn-relative mapping module is contractible

`hornMod N n` (families `Δ[r] ⊗ Δ[n+1] ⟶ U N` vanishing on the faces `i ≠ 0`) is contracted onto
zero by the cone `(β, α) ↦ (k ↦ 0 if β k = 0, else α k)`, `Δ[1] ⊗ Δ[n+1] ⟶ Δ[n+1]` (`hornConeS`): it
fixes the faces `i ≠ 0` (it never hits a missed vertex `i ≠ 0`, `hornConeS_ne`), is the identity at
`β = 1` and constant at the vertex `0` at `β = 0` (which lies on the face `δ_{n+1}`).

* `horn_vanish`: a horn-relative family vanishes on every simplex of `Δ[n+1]` missing a vertex
  `i ≠ 0`;
* `hornContr`, `hornContr_zero`, `hornContr_one`: the contraction;
* **`subsingleton_NH_hornMod`**: `H_b(U (hornMod N n); R) = 0` for `b ≥ 1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo

open StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence SSet

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### The cone -/

/-- The cone function `k ↦ 0 if β k = 0, else α k`. -/
def coneFun {m : SimplexCategory} {n : ℕ} (β : m ⟶ ⦋1⦌) (α : m ⟶ ⦋n + 1⦌) : m ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk ⟨fun k => if β.toOrderHom k = 0 then 0 else α.toOrderHom k,
    fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exfalso
        have := β.toOrderHom.monotone h
        rw [hb] at this
        exact ha (le_antisymm this (Fin.zero_le _))
      · exact α.toOrderHom.monotone h⟩

lemma coneFun_apply {m : SimplexCategory} {n : ℕ} (β : m ⟶ ⦋1⦌) (α : m ⟶ ⦋n + 1⦌) (k : Fin (m.len + 1)) :
    (coneFun β α).toOrderHom k = if β.toOrderHom k = 0 then 0 else α.toOrderHom k := rfl

/-- **The cone** `Δ[1] ⊗ Δ[n+1] ⟶ Δ[n+1]`. -/
def hornConeS (n : ℕ) : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Δ[n + 1] where
  app _ := TypeCat.ofHom fun x => SSet.stdSimplex.objEquiv.symm
    (coneFun (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2))
  naturality _ _ _ := rfl

lemma objEquiv_hornConeS {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1]).obj m) :
    SSet.stdSimplex.objEquiv ((hornConeS n).app m x) =
      coneFun (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2) :=
  Equiv.apply_symm_apply _ _

/-- The cone misses every vertex `i ≠ 0` missed by `α`. -/
lemma hornConeS_ne {n : ℕ} {m : SimplexCategoryᵒᵖ} (x : ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1]).obj m)
    (i : Fin (n + 2)) (hi : i ≠ 0) (hmiss : ∀ k, (SSet.stdSimplex.objEquiv x.2).toOrderHom k ≠ i)
    (k) : (SSet.stdSimplex.objEquiv ((hornConeS n).app m x)).toOrderHom k ≠ i := by
  rw [objEquiv_hornConeS, coneFun_apply]
  split_ifs
  · exact fun h => hi h.symm
  · exact hmiss k

/-- The reparametrization `(γ, α) ↦ (γ, cone(t ∘ γ, α))` of `Δ[r] ⊗ Δ[n+1]`. -/
def reparamC (n : ℕ) {r : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj r) :
    SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1] ⟶ SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1] :=
  lift (fst _ _) (lift (fst _ _ ≫ SSet.yonedaEquiv.symm t) (snd _ _) ≫ hornConeS n)

/-! ### Horn-relative families -/

variable {R : Type u} [CommRing R] (N : SimplicialObject (ModuleCat.{u} R)) (n : ℕ)

/-- **A horn-relative family vanishes on every simplex missing a vertex `i ≠ 0`.** -/
theorem horn_vanish {r : SimplexCategoryᵒᵖ} (g : (hornMod N n).obj r) {m : SimplexCategoryᵒᵖ}
    (y : (SSet.stdSimplex.obj r.unop ⊗ Δ[n + 1]).obj m) (i : Fin (n + 2)) (hi : i ≠ 0)
    (hmiss : ∀ k, (SSet.stdSimplex.objEquiv y.2).toOrderHom k ≠ i) : g.1.1 m y = 0 := by
  obtain ⟨θ', hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' _ i hmiss
  have hmem := (mem_faceVanishS N g.1).1 g.2 i hi
  have h := congrArg (fun h : (mapMod Δ[n] N).obj r => h.1 m (y.1, SSet.stdSimplex.objEquiv.symm θ'))
    hmem
  have hy : y = (SSet.stdSimplex.obj r.unop ◁ SSet.stdSimplex.map (SimplexCategory.δ i)).app m
      (y.1, SSet.stdSimplex.objEquiv.symm θ') := by
    refine Prod.ext rfl ?_
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv y.2 = SSet.stdSimplex.objEquiv
      ((SSet.stdSimplex.{u}.map (SimplexCategory.δ i)).app m (SSet.stdSimplex.objEquiv.symm θ'))
    rw [hθ]
    rfl
  rw [hy]
  exact h

/-- **The contraction** `(g, t) ↦ g ∘ reparamC t` of `U (hornMod N n)`. -/
def hornContr : UM (hornMod N n) ⊗ Δ[1] ⟶ UM (hornMod N n) where
  app r := TypeCat.ofHom fun x => ⟨homSubPre (reparamC n x.2) N x.1.1,
    (mem_faceVanishS N _).2 fun i hi => by
      apply Subtype.ext
      funext m y
      refine horn_vanish N n x.1 _ i hi ?_
      intro k
      refine hornConeS_ne _ i hi ?_ k
      intro k'
      change i.succAbove ((SSet.stdSimplex.objEquiv y.2).toOrderHom k') ≠ i
      exact Fin.succAbove_ne _ _⟩
  naturality r r' θ := by
    ext x
    apply Subtype.ext
    apply Subtype.ext
    rfl

lemma hornContr_zero : ι₀ ≫ hornContr N n = SSet.const (zeroV (hornMod N n)) := by
  ext r x
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  change x.1.1 m (y.1, (hornConeS n).app m ((SSet.yonedaEquiv.symm (cst r 0)).app m y.1, y.2)) = 0
  refine horn_vanish N n x _ (Fin.last (n + 1)) (by simp [Fin.ext_iff]) fun k => ?_
  refine fun h => ?_
  erw [objEquiv_hornConeS, coneFun_apply] at h
  have hc : (SSet.yonedaEquiv.symm (cst r 0)).app m y.1 = cst m 0 := by
    rw [SSet.yonedaEquiv_symm_app]
    exact map_cst _ 0
  rw [hc, ite_eq_left_of_eq_true _ _ (eq_true (by rw [Equiv.apply_symm_apply]; rfl))] at h
  exact absurd (congrArg Fin.val h) (by simp)

lemma hornContr_one : ι₁ ≫ hornContr N n = 𝟙 _ := by
  ext r x
  apply Subtype.ext
  apply Subtype.ext
  funext m y
  change x.1.1 m (y.1, (hornConeS n).app m ((SSet.yonedaEquiv.symm (cst r 1)).app m y.1, y.2)) =
    x.1.1 m y
  have hc : (SSet.yonedaEquiv.symm (cst r 1)).app m y.1 = cst m 1 := by
    rw [SSet.yonedaEquiv_symm_app]
    exact map_cst _ 1
  have hy : (hornConeS n).app m (cst m 1, y.2) = y.2 := by
    apply SSet.stdSimplex.objEquiv.injective
    erw [objEquiv_hornConeS]
    ext k : 3
    rw [coneFun_apply, ite_eq_right_of_eq_false _ _
      (eq_false (by rw [Equiv.apply_symm_apply]; exact one_ne_zero))]
  rw [hc, hy]
  rfl

/-- **The horn-relative mapping module is contractible**: `H_b(U (hornMod N n)) = 0`, `b ≥ 1`. -/
theorem subsingleton_NH_hornMod (b : ℕ) (hb : 1 ≤ b) : Subsingleton (NH R b (UM (hornMod N n))) := by
  have h := mkHomotopy_aux (R := R) (hornContr N n) (hornContr_zero N n) (hornContr_one N n) b
  rw [nH_const_eq_zero R b hb, nH_id] at h
  refine ⟨fun x y => ?_⟩
  have hx : ∀ z : NH R b (UM (hornMod N n)), z = 0 := fun z => by
    have := congrArg (fun f => f.hom z) h
    simpa using this.symm
  rw [hx x, hx y]

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo
