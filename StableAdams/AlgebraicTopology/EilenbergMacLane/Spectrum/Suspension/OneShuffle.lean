module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `(1, q)`-shuffles

`shuf1 q i` (`i : Fin (q + 1)`) is the shuffle whose single first-coordinate step is at position `i`:
`t ↦ (𝟙[t > i], σ_i t)` (read through the identification `⦋1 + q⦌ = ⦋q + 1⦌`). Its sign is `(-1)^i`
(`sign_shuf1`), its projections are the step map and `eqToHom ≫ σ_i` (`shuffleSndHom_shuf1`,
`shuffleFstHom_shuf1`), and every `(1, q)`-shuffle is of this form (`shuf1Equiv`).
-/

noncomputable section

open CategoryTheory Finset Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.Shuffle SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

theorem one_add_eq (q : ℕ) : 1 + q + 1 = q + 1 + 1 := by omega

/-- The step map `[q + 1] → [1]`. -/
def stepFst {q : ℕ} (i : Fin (q + 1)) (t : Fin (q + 2)) : Fin 2 := if t ≤ i.castSucc then 0 else 1

theorem stepFst_val_add {q : ℕ} (i : Fin (q + 1)) (t : Fin (q + 2)) :
    ((stepFst i t : Fin 2) : ℕ) + ((Fin.predAbove i t : Fin (q + 1)) : ℕ) = t := by
  unfold stepFst
  split_ifs with h
  · rw [Fin.predAbove_of_le_castSucc _ _ h]; simp
  · have h' : i.castSucc < t := lt_of_not_ge h
    rw [Fin.predAbove_of_castSucc_lt _ _ h']
    rw [Fin.lt_def] at h'
    simp only [Fin.val_one, Fin.val_pred, Fin.val_castSucc] at h' ⊢
    omega

theorem stepFst_mono {q : ℕ} (i : Fin (q + 1)) {t t' : Fin (q + 2)} (h : t ≤ t') : stepFst i t ≤ stepFst i t' := by
  unfold stepFst
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Fin.zero_le _
  · exact absurd (h.trans h2) h1
  · exact le_rfl

/-- **The `(1, q)`-shuffle with step at `i`.** -/
def shuf1 (q : ℕ) (i : Fin (q + 1)) : Shuffle 1 q :=
  ⟨⟨fun t => (stepFst i (Fin.cast (one_add_eq q) t), Fin.predAbove i (Fin.cast (one_add_eq q) t)),
    fun t t' h => Prod.mk_le_mk.2 ⟨stepFst_mono i ((Fin.castOrderIso (one_add_eq q)).monotone h),
      Fin.predAbove_right_monotone i ((Fin.castOrderIso (one_add_eq q)).monotone h)⟩⟩, fun t t' h => by
    have h1 := congrArg (fun p : Fin 2 × Fin (q + 1) => (p.1 : ℕ) + (p.2 : ℕ)) h
    change ((stepFst i (Fin.cast (one_add_eq q) t) : ℕ) + (Fin.predAbove i (Fin.cast (one_add_eq q) t) : ℕ) =
      (stepFst i (Fin.cast (one_add_eq q) t') : ℕ) + (Fin.predAbove i (Fin.cast (one_add_eq q) t') : ℕ)) at h1
    rw [stepFst_val_add, stepFst_val_add, Fin.val_cast, Fin.val_cast] at h1
    exact Fin.ext h1⟩

theorem shuf1_apply (q : ℕ) (i : Fin (q + 1)) (t : Fin (1 + q + 1)) :
    (shuf1 q i).1 t = (stepFst i (Fin.cast (one_add_eq q) t), Fin.predAbove i (Fin.cast (one_add_eq q) t)) := rfl

theorem obj_one_add (q : ℕ) : (⦋1 + q⦌ : SimplexCategory) = ⦋q + 1⦌ := by rw [Nat.add_comm]

theorem shuffleSndHom_shuf1 (q : ℕ) (i : Fin (q + 1)) :
    shuffleSndHom (shuf1 q i) = eqToHom (obj_one_add q) ≫ SimplexCategory.σ i := by
  ext t : 3
  simp only [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  rfl

/-- The step map as a morphism `⦋q + 1⦌ ⟶ ⦋1⦌`. -/
def stepHom (q : ℕ) (i : Fin (q + 1)) : (⦋q + 1⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨stepFst i, fun _ _ h => stepFst_mono i h⟩

theorem shuffleFstHom_shuf1 (q : ℕ) (i : Fin (q + 1)) :
    shuffleFstHom (shuf1 q i) = eqToHom (obj_one_add q) ≫ stepHom q i := by
  ext t : 3
  simp only [SimplexCategory.comp_toOrderHom, SimplexCategory.eqToHom_toOrderHom]
  rfl

/-- **`sign (shuf1 q i) = (-1)^i`.** -/
theorem sign_shuf1 (q : ℕ) (i : Fin (q + 1)) : (shuf1 q i).sign = (-1 : ℤ) ^ (i : ℕ) := by
  unfold Shuffle.sign Shuffle.invCount
  congr 1
  have key : ∀ r : Fin (1 + q),
      (if ((shuf1 q i).1 (Fin.castSucc r)).1 < ((shuf1 q i).1 (Fin.succ r)).1 then
        ((((shuf1 q i).1 (Fin.castSucc r)).2 : Fin (q + 1)) : ℕ) else 0) = if (r : ℕ) = i then (i : ℕ) else 0 := by
    intro r
    have hv := stepFst_val_add i (Fin.cast (one_add_eq q) (Fin.castSucc r))
    simp only [shuf1_apply, stepFst] at hv ⊢
    split_ifs at hv ⊢ <;> simp_all [Fin.le_def, Fin.lt_def] <;> omega
  rw [Finset.sum_congr rfl fun r _ => key r, Finset.sum_eq_single (⟨i, by omega⟩ : Fin (1 + q))]
  · simp
  · intro r _ hr
    rw [ite_eq_right (fun h => hr (Fin.ext h))]
  · simp

/-- Every `(1, q)`-shuffle is some `shuf1 q i`. -/
theorem shuf1_surjective (q : ℕ) : Function.Surjective (shuf1 q) := by
  classical
  intro μ
  let S := univ.filter fun t : Fin (1 + q + 1) => (μ.1 t).1 = 0
  have h0 : (0 : Fin (1 + q + 1)) ∈ S := by simp [S, apply_zero μ]
  let c := S.max' ⟨0, h0⟩
  have hc : (μ.1 c).1 = 0 := by have := S.max'_mem ⟨0, h0⟩; simpa [S] using this
  have hcq : (c : ℕ) < q + 1 := by
    have hl := apply_last μ
    by_contra hge
    have hcl : c = Fin.last (1 + q) := Fin.ext (by have := c.isLt; simp; omega)
    rw [hcl, hl] at hc
    simp at hc
  let i : Fin (q + 1) := ⟨c, hcq⟩
  refine ⟨i, Subtype.ext (OrderHom.ext _ _ (funext fun t => ?_))⟩
  have hfst : (μ.1 t).1 = stepFst i (Fin.cast (one_add_eq q) t) := by
    unfold stepFst
    split_ifs with h
    · have hle : t ≤ c := by rw [Fin.le_def] at h ⊢; simpa [i] using h
      have := μ.1.monotone hle
      have h1 : (μ.1 t).1 ≤ (μ.1 c).1 := (Prod.mk_le_mk.1 this).1
      rw [show (μ.1 c).1 = 0 from hc] at h1
      exact le_antisymm h1 (Fin.zero_le _)
    · have hnot : t ∉ S := fun ht => h (by
        have := S.le_max' t ht
        rw [Fin.le_def] at this ⊢; simpa [i] using this)
      simp only [S, mem_filter, mem_univ, true_and] at hnot
      rcases Fin.eq_zero_or_eq_succ (μ.1 t).1 with h' | ⟨k, hk⟩
      · exact absurd h' hnot
      · rw [hk]; exact Fin.ext (by have := k.isLt; simp)
  refine Prod.ext ?_ (Fin.ext ?_)
  · exact hfst.symm
  · have h1 := coordSum_eq μ t
    have h2 := stepFst_val_add i (Fin.cast (one_add_eq q) t)
    change ((Fin.predAbove i (Fin.cast (one_add_eq q) t) : Fin (q + 1)) : ℕ) = ((μ.1 t).2 : ℕ)
    rw [hfst] at h1
    simp only [Fin.val_cast] at h2
    omega

theorem shuf1_injective (q : ℕ) : Function.Injective (shuf1 q) := by
  intro i i' h
  have hs : ∀ t : Fin (q + 2), stepFst i t = stepFst i' t := fun t => by
    have := congrArg (fun μ : Shuffle 1 q => (μ.1 (Fin.cast (one_add_eq q).symm t)).1) h
    simpa [shuf1_apply] using this
  have key : ∀ (a b : Fin (q + 1)), (∀ t, stepFst a t = stepFst b t) → a ≤ b := fun a b hab => by
    have := hab a.castSucc
    unfold stepFst at this
    rw [ite_eq_left le_rfl] at this
    split_ifs at this with hh
    · exact Fin.castSucc_le_castSucc_iff.1 hh
    · exact absurd this (by decide)
  exact le_antisymm (key i i' hs) (key i' i fun t => (hs t).symm)

/-- **`Fin (q + 1) ≃ Shuffle 1 q`.** -/
def shuf1Equiv (q : ℕ) : Fin (q + 1) ≃ Shuffle 1 q :=
  Equiv.ofBijective (shuf1 q) ⟨shuf1_injective q, shuf1_surjective q⟩

theorem obj_obj_one_add {C : Type*} [Category C] (X : BisimplicialObject C) (q : ℕ) :
    (X.obj (Opposite.op ⦋1 + q⦌)).obj (Opposite.op ⦋1 + q⦌) = (X.obj (Opposite.op ⦋q + 1⦌)).obj (Opposite.op ⦋q + 1⦌) := by
  rw [obj_one_add]

/-- The explicit `(1, q)` shuffle component. -/
noncomputable def ezOne {C : Type*} [Category C] [Preadditive C] (X : BisimplicialObject C) (q : ℕ) :
    (X.obj (Opposite.op ⦋1⦌)).obj (Opposite.op ⦋q⦌) ⟶ (X.obj (Opposite.op ⦋q + 1⦌)).obj (Opposite.op ⦋q + 1⦌) :=
  ∑ i : Fin (q + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    ((X.obj (Opposite.op ⦋1⦌)).map (SimplexCategory.σ i).op ≫ (X.map (stepHom q i).op).app (Opposite.op ⦋q + 1⦌))

/-- **The `(1, q)` shuffle component is the explicit step sum.** -/
theorem ezComponent_one {C : Type*} [Category C] [Abelian C] (X : BisimplicialObject C) (q : ℕ) :
    ezComponent X 1 q ≫ eqToHom (obj_obj_one_add X q) = ezOne X q := by
  unfold ezComponent ezOne
  rw [Preadditive.sum_comp]
  refine Fintype.sum_equiv (shuf1Equiv q).symm _ (fun i => ((-1 : ℤ) ^ (i : ℕ)) •
      ((X.obj (Opposite.op ⦋1⦌)).map (SimplexCategory.σ i).op ≫ (X.map (stepHom q i).op).app (Opposite.op ⦋q + 1⦌)))
    (fun μ => ?_)
  · obtain ⟨i, rfl⟩ := (shuf1Equiv q).surjective μ
    rw [Equiv.symm_apply_apply]
    change ((shuf1 q i).sign • _) ≫ _ = _
    rw [sign_shuf1, Preadditive.zsmul_comp, show (shuf1Equiv q) i = shuf1 q i from rfl, shuffleSndHom_shuf1,
      shuffleFstHom_shuf1]
    congr 1
    rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, NatTrans.comp_app, Category.assoc, Category.assoc]
    congr 1
    rw [eqToHom_op, eqToHom_map X, eqToHom_app]
    have gen : ∀ (a b : SimplexCategoryᵒᵖ) (h : b = a) (F : X.obj (Opposite.op ⦋1⦌) ⟶ X.obj (Opposite.op ⦋q + 1⦌))
        (c : C) (h2 : (X.obj (Opposite.op ⦋q + 1⦌)).obj a = c) (h3 : c = (X.obj (Opposite.op ⦋q + 1⦌)).obj b),
        (X.obj (Opposite.op ⦋1⦌)).map (eqToHom h) ≫ (F.app a ≫ eqToHom h2) ≫ eqToHom h3 = F.app b := by
      intro a b h F c h2 h3; subst h; subst h2; simp
    exact gen _ _ _ _ _ _ _

end StableAdams.ConnectiveComplexKTheory.HZ
