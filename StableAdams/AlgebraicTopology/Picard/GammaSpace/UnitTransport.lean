module

public import StableAdams.AlgebraicTopology.Picard.GammaSpace.SegalMonoid
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Data.ZMod.Defs
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.PicardGammaSpace.SegalTypes

noncomputable section
universe u

def dropHead (n : ℕ) : FinPt.of (n + 1) ⟶ FinPt.of n :=
  ⟨Fin.cases 0 id, rfl⟩

def tailMap {n : ℕ} (f : FinPt.of (n + 1) ⟶ FinPt.of 1) :
    FinPt.of n ⟶ FinPt.of 1 :=
  ⟨Fin.cases 0 (fun j => f.toFun j.succ.succ), rfl⟩

def splitMap {n : ℕ} (f : FinPt.of (n + 1) ⟶ FinPt.of 1) :
    FinPt.of (n + 1) ⟶ FinPt.of 2 :=
  ⟨fun j => if f.toFun j = 0 then 0 else if j = 1 then 1 else 2, by simp⟩

theorem dropHead_proj (n : ℕ) (i : Fin n) :
    dropHead n ≫ FinPt.proj n i = FinPt.proj (n + 1) i.succ := by
  apply FinPt.hom_ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [dropHead, FinPt.proj]
  · simp [dropHead, FinPt.proj]
    rfl

theorem splitMap_fold {n : ℕ} (f : FinPt.of (n + 1) ⟶ FinPt.of 1) :
    splitMap f ≫ FinPt.fold 2 = f := by
  apply FinPt.hom_ext
  intro j
  have hf : f.toFun j = 0 ∨ f.toFun j = 1 := by
    have hlt : (f.toFun j).val < 2 := (f.toFun j).isLt
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
    omega
  rcases hf with hf | hf
  · simp [splitMap, FinPt.fold, hf]
  · by_cases hj : j = 1
    · subst j
      simp [splitMap, FinPt.fold, hf]
    · simp [splitMap, FinPt.fold, hj, hf]

theorem splitMap_proj_one {n : ℕ} (f : FinPt.of (n + 1) ⟶ FinPt.of 1) :
    splitMap f ≫ FinPt.proj 2 1 = dropHead n ≫ tailMap f := by
  apply FinPt.hom_ext
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [splitMap, FinPt.proj, dropHead, tailMap]
  · refine Fin.cases ?_ (fun k => ?_) k
    · by_cases hf : f.toFun 1 = 0 <;>
        simp [splitMap, FinPt.proj, dropHead, tailMap, hf] <;>
        rw [← Fin.succ_zero_eq_one] <;> rfl
    · have hf : f.toFun k.succ.succ = 0 ∨ f.toFun k.succ.succ = 1 := by
        have hlt : (f.toFun k.succ.succ).val < 2 := (f.toFun k.succ.succ).isLt
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
        omega
      have hk : k.succ.succ ≠ (1 : Fin (n + 2)) := by
        intro h
        exact Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
      rcases hf with hf | hf <;>
        simp [splitMap, FinPt.proj, dropHead, tailMap, hf, hk]

theorem splitMap_proj_zero {n : ℕ} (f : FinPt.of (n + 1) ⟶ FinPt.of 1) :
    splitMap f ≫ FinPt.proj 2 0 =
      if f.toFun 1 = 0 then FinPt.zeroHom _ _ else FinPt.proj (n + 1) 0 := by
  apply FinPt.hom_ext
  intro j
  by_cases hf : f.toFun 1 = 0
  · rw [ite_eq_left hf]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [splitMap, FinPt.proj, FinPt.zeroHom]
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp [splitMap, FinPt.proj, FinPt.zeroHom, hf]
      · have hk : k.succ.succ ≠ (1 : Fin (n + 2)) := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
        by_cases h : f.toFun k.succ.succ = 0 <;> simp [splitMap, FinPt.proj, FinPt.zeroHom, hk, h]
  · rw [ite_eq_right hf]
    refine Fin.cases ?_ (fun k => ?_) j
    · simp [splitMap, FinPt.proj]
    · refine Fin.cases ?_ (fun k => ?_) k
      · simp [splitMap, FinPt.proj, hf]
      · have hk : k.succ.succ ≠ (1 : Fin (n + 2)) := by
          intro h
          exact Fin.succ_ne_zero k (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
        by_cases h : f.toFun k.succ.succ = 0 <;> simp [splitMap, FinPt.proj, hk, h]

variable (F : FinPt ⥤ Type u) (hF : ∀ n, Function.Bijective (segal F n))

theorem selected_isUnit (n : ℕ) (f : FinPt.of n ⟶ FinPt.of 1) (x : level F n) :
    letI := commMonoid F hF
    (∀ i : Fin n, IsUnit (F.map (FinPt.proj n i) x)) → IsUnit (F.map f x) := by
  let := commMonoid F hF
  induction n with
  | zero =>
    intro hx
    rw [FinPt.hom_zero_ext f (FinPt.fromZero _), zero_unique F hF x]
    exact isUnit_one
  | succ n ih =>
    intro hx
    have htail : ∀ i : Fin n, IsUnit (F.map (FinPt.proj n i) (F.map (dropHead n) x)) := by
      intro i
      rw [← act_comp, dropHead_proj]
      exact hx i.succ
    have ht := ih (tailMap f) (F.map (dropHead n) x) htail
    have hfirst : IsUnit (F.map (FinPt.proj 2 0) (F.map (splitMap f) x)) := by
      rw [← act_comp, splitMap_proj_zero]
      split
      · rw [act_zero F hF]; exact isUnit_one
      · exact hx 0
    have hlast : IsUnit (F.map (FinPt.proj 2 1) (F.map (splitMap f) x)) := by
      rw [← act_comp, splitMap_proj_one, act_comp]
      exact ht
    have hm := hfirst.mul hlast
    change IsUnit (mul F hF _ _) at hm
    rw [mul_eq F hF (F.map (splitMap f) x) rfl rfl, ← act_comp, splitMap_fold] at hm
    exact hm

theorem all_units_transport {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n) (x : level F m) :
    letI := commMonoid F hF
    (∀ i : Fin m, IsUnit (F.map (FinPt.proj m i) x)) →
      ∀ j : Fin n, IsUnit (F.map (FinPt.proj n j) (F.map f x)) := by
  let := commMonoid F hF
  intro hx j
  rw [← act_comp]
  exact selected_isUnit F hF m (f ≫ FinPt.proj n j) x hx

end
end StableAdams.PicardGammaSpace.SegalTypes
