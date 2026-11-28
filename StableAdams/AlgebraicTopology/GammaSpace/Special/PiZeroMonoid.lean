module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication

@[expose] public section

/-!
# The commutative monoid `π₀ B(𝟏)` of a special Γ-space

For a special Γ-space `B`, the Segal maps induce bijections `π₀ B(𝐧) ≃ (π₀ B(𝟏))ⁿ`
(`GammaSpace.piZeroSegalEquiv`), using that weak equivalences are bijective on `π₀` and that
`π₀` commutes with degreewise powers. The multiplication of `π₀ B(𝟏)` is
`π₀ B(𝟏)² ≃ π₀ B(𝟐) → π₀ B(𝟏)`, the second map induced by the fold map, and the
unit is the component of the basepoint. It is commutative (twist of `𝟐`), unital
(inclusion `𝟏 → 𝟐`) and associative (via `B(𝟑)`): `GammaSpace.piZeroCommMonoid`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace GammaSpace

variable (B : GammaSpace.{u})

/-- The underlying simplicial set of `B(𝐧)`. -/
abbrev level (n : ℕ) : SSet.{u} := PtSSet.toSSet.obj (B.obj.obj (FinPt.of n))

/-- The map `π₀ B(𝐦) → π₀ B(𝐧)` induced by a based map `𝐦 → 𝐧`. -/
def piZeroAct {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n) :
    (B.level m).π₀ → (B.level n).π₀ :=
  SSet.mapπ₀ (PtSSet.toSSet.map (B.obj.map f))

@[simp] lemma piZeroAct_mk {m n : ℕ} (f : FinPt.of m ⟶ FinPt.of n)
    (x : (B.obj.obj (FinPt.of m)).obj (op ⦋0⦌)) :
    B.piZeroAct f (SSet.π₀.mk x) = SSet.π₀.mk (B.act f _ x) := rfl

@[elab_as_elim]
lemma piZero_induction {n : ℕ} {motive : (B.level n).π₀ → Prop}
    (mk : ∀ x : (B.obj.obj (FinPt.of n)).obj (op ⦋0⦌), motive (SSet.π₀.mk x))
    (a : (B.level n).π₀) : motive a :=
  SSet.π₀.rec mk a

/-- The Segal comparison on components, `π₀ B(𝐧) → (π₀ B(𝟏))ⁿ`. -/
def piZeroSegal (n : ℕ) (a : (B.level n).π₀) : Fin n → (B.level 1).π₀ :=
  fun i => B.piZeroAct (FinPt.proj n i) a

lemma piZeroSegal_eq (n : ℕ) :
    B.piZeroSegal n = piZeroPowEquiv (B.level 1) n ∘ SSet.mapπ₀ (B.segalMap n) := by
  funext a
  induction a with | mk x => rfl

variable {B}

lemma piZeroSegal_bijective (hB : B.IsSpecial) (n : ℕ) :
    Function.Bijective (B.piZeroSegal n) := by
  rw [piZeroSegal_eq]
  exact (piZeroPowEquiv _ n).bijective.comp (hB n).bijective_mapπ₀

/-- For a special Γ-space, the Segal bijection `π₀ B(𝐧) ≃ (π₀ B(𝟏))ⁿ`. -/
noncomputable def piZeroSegalEquiv (hB : B.IsSpecial) (n : ℕ) :
    (B.level n).π₀ ≃ (Fin n → (B.level 1).π₀) :=
  Equiv.ofBijective _ (piZeroSegal_bijective hB n)

@[simp] lemma piZeroSegalEquiv_apply (hB : B.IsSpecial) (n : ℕ) (a : (B.level n).π₀) :
    piZeroSegalEquiv hB n a = B.piZeroSegal n a := rfl

/-- The multiplication of `π₀ B(𝟏)`. -/
noncomputable def piZeroMul (hB : B.IsSpecial) (a b : (B.level 1).π₀) : (B.level 1).π₀ :=
  B.piZeroAct (FinPt.fold 2) ((piZeroSegalEquiv hB 2).symm ![a, b])

variable (B) in
/-- The unit of `π₀ B(𝟏)`: the component of the basepoint. -/
def piZeroOne : (B.level 1).π₀ := SSet.π₀.mk ((B.obj.obj (FinPt.of 1)).obj (op ⦋0⦌)).point

/-- The product of two components, computed from any vertex of `B(𝟐)` with the prescribed
Segal projections. -/
lemma piZeroMul_eq (hB : B.IsSpecial) (x : (B.obj.obj (FinPt.of 2)).obj (op ⦋0⦌))
    {a b : (B.level 1).π₀} (ha : SSet.π₀.mk (B.act (FinPt.proj 2 0) _ x) = a)
    (hb : SSet.π₀.mk (B.act (FinPt.proj 2 1) _ x) = b) :
    piZeroMul hB a b = SSet.π₀.mk (B.act (FinPt.fold 2) _ x) := by
  have : (piZeroSegalEquiv hB 2).symm ![a, b] = SSet.π₀.mk x := by
    rw [Equiv.symm_apply_eq]
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  rw [piZeroMul, this, piZeroAct_mk]

/-- The product of the Segal projections of a component of `B(𝟐)` is its image under the
fold map. -/
lemma piZeroMul_piZeroAct_proj (hB : B.IsSpecial) (c : (B.level 2).π₀) :
    piZeroMul hB (B.piZeroAct (FinPt.proj 2 0) c) (B.piZeroAct (FinPt.proj 2 1) c) =
      B.piZeroAct (FinPt.fold 2) c := by
  induction c with | mk x => exact piZeroMul_eq hB x rfl rfl

/-- Every pair of components is realized by a vertex of `B(𝟐)`. -/
lemma exists_vertex_two (hB : B.IsSpecial) (a b : (B.level 1).π₀) :
    ∃ x : (B.obj.obj (FinPt.of 2)).obj (op ⦋0⦌),
      SSet.π₀.mk (B.act (FinPt.proj 2 0) _ x) = a ∧
        SSet.π₀.mk (B.act (FinPt.proj 2 1) _ x) = b := by
  obtain ⟨c, hc⟩ := (piZeroSegal_bijective hB 2).2 ![a, b]
  induction c with | mk x => exact ⟨x, congrFun hc 0, congrFun hc 1⟩

/-! ### Based maps used for the monoid laws -/

/-- The inclusion `𝟏 → 𝟐` of the second summand. -/
def inclTwo : FinPt.of 1 ⟶ FinPt.of 2 := ⟨![0, 2], rfl⟩

/-- `𝟑 → 𝟐`, `1 ↦ 1, 2 ↦ 2, 3 ↦ 0`. -/
def q12 : FinPt.of 3 ⟶ FinPt.of 2 := ⟨![0, 1, 2, 0], rfl⟩
/-- `𝟑 → 𝟏`, `1, 2 ↦ 1, 3 ↦ 0`. -/
def p12 : FinPt.of 3 ⟶ FinPt.of 1 := ⟨![0, 1, 1, 0], rfl⟩
/-- `𝟑 → 𝟐`, `1, 2 ↦ 1, 3 ↦ 2`. -/
def m12 : FinPt.of 3 ⟶ FinPt.of 2 := ⟨![0, 1, 1, 2], rfl⟩
/-- `𝟑 → 𝟐`, `1 ↦ 0, 2 ↦ 1, 3 ↦ 2`. -/
def q23 : FinPt.of 3 ⟶ FinPt.of 2 := ⟨![0, 0, 1, 2], rfl⟩
/-- `𝟑 → 𝟏`, `1 ↦ 0, 2, 3 ↦ 1`. -/
def p23 : FinPt.of 3 ⟶ FinPt.of 1 := ⟨![0, 0, 1, 1], rfl⟩
/-- `𝟑 → 𝟐`, `1 ↦ 1, 2, 3 ↦ 2`. -/
def m23 : FinPt.of 3 ⟶ FinPt.of 2 := ⟨![0, 1, 2, 2], rfl⟩

section Relations

open FinPt

lemma inclTwo_proj_zero : inclTwo ≫ proj 2 0 = zeroHom _ _ := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma inclTwo_proj_one : inclTwo ≫ proj 2 1 = 𝟙 _ := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma inclTwo_fold : inclTwo ≫ fold 2 = 𝟙 _ := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q12_proj_zero : q12 ≫ proj 2 0 = proj 3 0 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q12_proj_one : q12 ≫ proj 2 1 = proj 3 1 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q12_fold : q12 ≫ fold 2 = p12 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m12_proj_zero : m12 ≫ proj 2 0 = p12 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m12_proj_one : m12 ≫ proj 2 1 = proj 3 2 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m12_fold : m12 ≫ fold 2 = fold 3 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q23_proj_zero : q23 ≫ proj 2 0 = proj 3 1 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q23_proj_one : q23 ≫ proj 2 1 = proj 3 2 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma q23_fold : q23 ≫ fold 2 = p23 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m23_proj_zero : m23 ≫ proj 2 0 = proj 3 0 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m23_proj_one : m23 ≫ proj 2 1 = p23 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl
lemma m23_fold : m23 ≫ fold 2 = fold 3 := by
  refine hom_ext fun j => ?_; fin_cases j <;> rfl

end Relations

/-! ### The monoid laws -/

lemma piZeroMul_comm (hB : B.IsSpecial) (a b : (B.level 1).π₀) :
    piZeroMul hB a b = piZeroMul hB b a := by
  obtain ⟨x, ha, hb⟩ := exists_vertex_two hB a b
  rw [piZeroMul_eq hB x ha hb, piZeroMul_eq hB (B.act twist _ x), ← act_comp, twist_fold]
  · rw [← act_comp, twist_proj]; exact hb
  · rw [← act_comp, twist_proj]; exact ha

lemma piZeroOne_mul (hB : B.IsSpecial) (a : (B.level 1).π₀) :
    piZeroMul hB (B.piZeroOne) a = a := by
  induction a using piZero_induction with | mk y => ?_
  rw [piZeroMul_eq hB (B.act inclTwo _ y), ← act_comp, inclTwo_fold, act_id]
  · rw [← act_comp, inclTwo_proj_zero, act_zeroHom]; rfl
  · rw [← act_comp, inclTwo_proj_one, act_id]

lemma piZeroMul_one (hB : B.IsSpecial) (a : (B.level 1).π₀) :
    piZeroMul hB a (B.piZeroOne) = a :=
  (piZeroMul_comm hB _ _).trans (piZeroOne_mul hB a)

lemma piZeroMul_assoc (hB : B.IsSpecial) (a b c : (B.level 1).π₀) :
    piZeroMul hB (piZeroMul hB a b) c = piZeroMul hB a (piZeroMul hB b c) := by
  obtain ⟨w, hw⟩ := (piZeroSegal_bijective hB 3).2 ![a, b, c]
  induction w using piZero_induction with | mk w => ?_
  have ha : SSet.π₀.mk (B.act (FinPt.proj 3 0) _ w) = a := congrFun hw 0
  have hb : SSet.π₀.mk (B.act (FinPt.proj 3 1) _ w) = b := congrFun hw 1
  have hc : SSet.π₀.mk (B.act (FinPt.proj 3 2) _ w) = c := congrFun hw 2
  have hab : piZeroMul hB a b = SSet.π₀.mk (B.act p12 _ w) := by
    rw [piZeroMul_eq hB (B.act q12 _ w), ← act_comp, q12_fold]
    · rw [← act_comp, q12_proj_zero]; exact ha
    · rw [← act_comp, q12_proj_one]; exact hb
  have hbc : piZeroMul hB b c = SSet.π₀.mk (B.act p23 _ w) := by
    rw [piZeroMul_eq hB (B.act q23 _ w), ← act_comp, q23_fold]
    · rw [← act_comp, q23_proj_zero]; exact hb
    · rw [← act_comp, q23_proj_one]; exact hc
  rw [piZeroMul_eq hB (B.act m12 _ w) (b := c), piZeroMul_eq hB (B.act m23 _ w) (a := a),
    ← act_comp, ← act_comp, m12_fold, m23_fold]
  · rw [← act_comp, m23_proj_zero]; exact ha
  · rw [← act_comp, m23_proj_one]; exact hbc.symm
  · rw [← act_comp, m12_proj_zero]; exact hab.symm
  · rw [← act_comp, m12_proj_one]; exact hc

/-- The commutative monoid of components `π₀ B(𝟏)` of a special Γ-space. -/
@[instance_reducible]
noncomputable def piZeroCommMonoid (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    CommMonoid (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))).π₀ where
  mul := piZeroMul hB
  one := B.piZeroOne
  mul_assoc := piZeroMul_assoc hB
  one_mul := piZeroOne_mul hB
  mul_one := piZeroMul_one hB
  mul_comm := piZeroMul_comm hB

lemma piZeroCommMonoid_mul (hB : B.IsSpecial) (a b : (B.level 1).π₀) :
    (piZeroCommMonoid B hB).mul a b = piZeroMul hB a b := rfl

lemma piZeroCommMonoid_one (hB : B.IsSpecial) :
    (piZeroCommMonoid B hB).one = B.piZeroOne := rfl

/-- In `piZeroCommMonoid`, the product of two components is the fold image of any vertex of
`B(𝟐)` whose Segal projections lie in them. -/
lemma piZeroCommMonoid_mul_eq (hB : B.IsSpecial) (x : (B.obj.obj (FinPt.of 2)).obj (op ⦋0⦌))
    {a b : (B.level 1).π₀} (ha : SSet.π₀.mk (B.act (FinPt.proj 2 0) _ x) = a)
    (hb : SSet.π₀.mk (B.act (FinPt.proj 2 1) _ x) = b) :
    letI := piZeroCommMonoid B hB
    a * b = SSet.π₀.mk (B.act (FinPt.fold 2) _ x) :=
  piZeroMul_eq hB x ha hb

lemma piZeroCommMonoid_one_eq (hB : B.IsSpecial) :
    letI := piZeroCommMonoid B hB
    (1 : (B.level 1).π₀) = SSet.π₀.mk ((B.obj.obj (FinPt.of 1)).obj (op ⦋0⦌)).point := rfl

end GammaSpace

end StableAdams.GammaSpaceHomotopyTheory
