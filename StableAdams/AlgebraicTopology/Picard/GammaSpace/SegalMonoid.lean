module

public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Types.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.GammaSpace

namespace StableAdams.PicardGammaSpace.SegalTypes

noncomputable section
universe u
variable (F : FinPt ⥤ Type u)

abbrev level (n : ℕ) := F.obj (FinPt.of n)
def segal (n : ℕ) (x : level F n) (i : Fin n) : level F 1 :=
  F.map (FinPt.proj n i) x

variable (hF : ∀ n, Function.Bijective (segal F n))

def segalEquiv (n : ℕ) : level F n ≃ (Fin n → level F 1) :=
  Equiv.ofBijective _ (hF n)

def zero : level F 0 := (segalEquiv F hF 0).symm Fin.elim0

theorem zero_unique (x : level F 0) : x = zero F hF := by
  apply (hF 0).1
  funext i
  exact Fin.elim0 i

def point (X : FinPt) : F.obj X := F.map (FinPt.fromZero X) (zero F hF)

theorem act_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) := by
  rw [F.map_comp]
  rfl

theorem act_id (X : FinPt) (x : F.obj X) : F.map (𝟙 X) x = x := by
  rw [F.map_id]
  rfl

theorem act_zero {X Y : FinPt} (x : F.obj X) :
    F.map (FinPt.zeroHom X Y) x = point F hF Y := by
  rw [FinPt.zeroHom_eq, act_comp, zero_unique F hF (F.map (FinPt.toZero X) x)]
  rfl

def mul (a b : level F 1) : level F 1 :=
  F.map (FinPt.fold 2) ((segalEquiv F hF 2).symm ![a, b])

theorem mul_eq (x : level F 2) {a b : level F 1}
    (ha : F.map (FinPt.proj 2 0) x = a) (hb : F.map (FinPt.proj 2 1) x = b) :
    mul F hF a b = F.map (FinPt.fold 2) x := by
  have he : (segalEquiv F hF 2).symm ![a, b] = x := by
    apply (segalEquiv F hF 2).injective
    rw [Equiv.apply_symm_apply]
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  rw [mul, he]

include hF in
theorem exists_two (a b : level F 1) :
    ∃ x : level F 2, F.map (FinPt.proj 2 0) x = a ∧ F.map (FinPt.proj 2 1) x = b := by
  obtain ⟨x, hx⟩ := (hF 2).2 ![a,b]
  exact ⟨x, congrFun hx 0, congrFun hx 1⟩

theorem mul_comm (a b : level F 1) : mul F hF a b = mul F hF b a := by
  obtain ⟨x, ha, hb⟩ := exists_two F hF a b
  rw [mul_eq F hF x ha hb, mul_eq F hF (F.map twist x), ← act_comp, twist_fold]
  · rw [← act_comp, twist_proj]; exact hb
  · rw [← act_comp, twist_proj]; exact ha

theorem one_mul (a : level F 1) : mul F hF (point F hF (FinPt.of 1)) a = a := by
  rw [mul_eq F hF (F.map inclTwo a), ← act_comp, inclTwo_fold, act_id]
  · rw [← act_comp, inclTwo_proj_zero, act_zero]
  · rw [← act_comp, inclTwo_proj_one, act_id]

theorem mul_one (a : level F 1) : mul F hF a (point F hF (FinPt.of 1)) = a :=
  (mul_comm F hF _ _).trans (one_mul F hF a)

theorem mul_assoc (a b c : level F 1) :
    mul F hF (mul F hF a b) c = mul F hF a (mul F hF b c) := by
  obtain ⟨w, hw⟩ := (hF 3).2 ![a,b,c]
  have ha : F.map (FinPt.proj 3 0) w = a := congrFun hw 0
  have hb : F.map (FinPt.proj 3 1) w = b := congrFun hw 1
  have hc : F.map (FinPt.proj 3 2) w = c := congrFun hw 2
  have hab : mul F hF a b = F.map p12 w := by
    rw [mul_eq F hF (F.map q12 w), ← act_comp, q12_fold]
    · rw [← act_comp, q12_proj_zero]; exact ha
    · rw [← act_comp, q12_proj_one]; exact hb
  have hbc : mul F hF b c = F.map p23 w := by
    rw [mul_eq F hF (F.map q23 w), ← act_comp, q23_fold]
    · rw [← act_comp, q23_proj_zero]; exact hb
    · rw [← act_comp, q23_proj_one]; exact hc
  rw [mul_eq F hF (F.map m12 w) (b := c), mul_eq F hF (F.map m23 w) (a := a),
    ← act_comp, ← act_comp, m12_fold, m23_fold]
  · rw [← act_comp, m23_proj_zero]; exact ha
  · rw [← act_comp, m23_proj_one]; exact hbc.symm
  · rw [← act_comp, m12_proj_zero]; exact hab.symm
  · rw [← act_comp, m12_proj_one]; exact hc

@[instance_reducible]
def commMonoid : CommMonoid (level F 1) where
  mul := mul F hF
  one := point F hF (FinPt.of 1)
  mul_assoc := mul_assoc F hF
  one_mul := one_mul F hF
  mul_one := mul_one F hF
  mul_comm := mul_comm F hF

theorem component_inverse_iff (a : level F 1) :
    let := commMonoid F hF
    IsUnit a ↔ ∃ b : level F 1, mul F hF a b = point F hF (FinPt.of 1) := by
  letI := commMonoid F hF
  exact isUnit_iff_exists_inv

end
end StableAdams.PicardGammaSpace.SegalTypes
