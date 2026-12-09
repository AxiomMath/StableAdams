module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.OneShuffle
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.PrismMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.Bisimplicial
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The shuffle of the suspension bisimplicial object is the prism of the curried structure map

For `v ∈ G_N(q)`, the column-one element `incl1 v = 1 ∧ v ∈ Vec M (S¹₁ ∧ Sᴺ_q)` of `susBis M N` satisfies
**`ezOne_susBis`**: `ezOne (susBis M N) q (incl1 v) = Ψ_q (curry σ_N v)`, the prism value of the actual curried
structure map. Also `unitFun_incl1`: the unit sends `incl1 v` back to `v`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Finset

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel PtSSet
open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

variable {M : Type} [AddCommGroup M]

/-- The nonbase point of `S¹₁`. -/
abbrev one1 : cOne.Elt := (1 : Fin 2)

/-- The column-one element `1 ∧ v`. -/
def incl1 (X : FinPt) (v : Vec M X) : Vec M (smashObj cOne X) := push (smashLeft cOne one1 X) v

theorem unitFun_incl1 (X : FinPt) (v : Vec M X) : unitFun M X (incl1 X v) = v := by
  refine Subtype.ext (funext fun j => ?_)
  rw [unitFun_apply]
  change (incl1 X v).1 (smashPair one1 j) = v.1 j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · have h0 : smashPair one1 (0 : X.Elt) = 0 := smashPair_zero_right _
    rw [h0]; exact ((incl1 X v).2).trans v.2.symm
  · have hne : smashPair one1 j'.succ ≠ 0 := by
      rw [Ne, smashPair_eq_zero_iff]
      rintro (h | h)
      · have := congrArg Fin.val h; change (1 : ℕ) = 0 at this; exact absurd this one_ne_zero
      · exact Fin.succ_ne_zero _ h
    unfold incl1
    rw [push_apply_ne (smashLeft cOne one1 X) v hne]
    refine (Finset.sum_eq_single_of_mem j'.succ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      fun t ht hne => absurd (smashPair_succ_injective (m := 1) (0 : Fin 1) (Finset.mem_filter.1 ht).2) hne)

theorem circle_step (q : ℕ) (i : Fin (q + 1)) :
    (circle.map (stepHom q i).op).toFun (1 : Fin 2) = (i.succ : Fin (q + 2)) := by
  change Circle.act (stepHom q i).toOrderHom (1 : Fin 2) = _
  have hc : Circle.cnt (stepHom q i).toOrderHom (1 : Fin 2) = i + 1 := by
    unfold Circle.cnt
    have : (univ.filter fun t : Fin (q + 2) => (stepHom q i).toOrderHom t < (1 : Fin 2)) =
        univ.filter fun t : Fin (q + 2) => (t : ℕ) < i + 1 := by
      ext t
      simp only [mem_filter, mem_univ, true_and]
      change stepFst i t < 1 ↔ _
      unfold stepFst
      split_ifs with h
      · simp only [Fin.le_def, Fin.val_castSucc] at h; simp; omega
      · simp only [Fin.le_def, Fin.val_castSucc] at h; simp; omega
    rw [this, Fin.card_filter_val_lt]
    omega
  unfold Circle.act
  rw [dite_eq_left (by rw [hc]; change (i : ℕ) + 1 < q + 1 + 1; omega)]
  exact Fin.ext hc

theorem hom_sum_apply {A B : ModuleCat.{0} ℤ} {n : ℕ} (f : Fin n → (A ⟶ B)) (x : A) :
    (∑ i, f i).hom x = ∑ i, (f i).hom x := by simp

theorem hom_zsmul_apply {A B : ModuleCat.{0} ℤ} (z : ℤ) (f : A ⟶ B) (x : A) : (z • f).hom x = z • f.hom x := by simp

/-- **The shuffle of `1 ∧ v` is the prism value of the curried structure map.** -/
theorem ezOne_susBis (N q : ℕ) (v : Vec M ((sphere N).obj (op ⦋q⦌))) :
    (ezOne (susBis M N) q).hom (incl1 _ v) = psiFun ((curryHom M N (op ⦋q⦌)) v) := by
  unfold ezOne psiFun
  refine (hom_sum_apply _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (hom_zsmul_apply _ _ _).trans (congrArg _ ?_)
  change push (smashHom (circle.map (stepHom q i).op) (𝟙 _)) (push (smashHom (𝟙 cOne) ((sphere N).map (SimplexCategory.σ i).op))
      (push (smashLeft cOne one1 _) v)) =
    push (smashLeft (circle.obj (op ⦋q + 1⦌)) (i.succ : Fin (q + 2)) _) (push ((sphere N).map (SimplexCategory.σ i).op) v)
  rw [← push_comp, ← push_comp, ← push_comp]
  congr 1
  rw [← Category.assoc, smashLeft_naturality, Category.assoc, smashLeft_naturality, Category.id_comp]
  congr 2
  exact circle_step q i

end StableAdams.ConnectiveComplexKTheory.HZ
