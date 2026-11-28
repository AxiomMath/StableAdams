module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex.MulStruct
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The homotopy relations on pointed simplices of a Kan complex

For a Kan complex `X`, the relations `RelStruct f g i` on `X.PtSimplex n x` are symmetric and
transitive, independent of `i`, and the "multiplication" relation `MulStruct` has unique and
existing outputs together with left inverses. This is the combinatorial input for the simplicial
homotopy groups `π n X x`.

Adapted from `TopCatModelCategory/SSet/PtSimplex.lean` in J. Riou's `topcat-model-category`,
revision `6c0c356`, using the Mathlib API
(`SSet.PtSimplex.RelStruct`, `MulStruct`, `MulStruct.assoc`). Degree-zero cases are proved with
explicit `2`-horn fillers.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanCx

open SSet SSet.PtSimplex

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- The relation `RelStruct · · 0`. -/
abbrev RelStruct₀ (f g : X.PtSimplex n x) := RelStruct f g 0

section Mul

variable [KanComplex X] {p q r : X.PtSimplex (n + 1) x} {i : Fin (n + 1)}

noncomputable def mulOneEqSymm (h : MulStruct p .const q i) : MulStruct q .const p i :=
  MulStruct.assoc h (MulStruct.mulOne _ i) (MulStruct.mulOne p i)

noncomputable def oneMulEqSymm (h : MulStruct .const p q i) : MulStruct .const q p i :=
  MulStruct.assoc' (MulStruct.oneMul _ i) h (MulStruct.oneMul p i)

noncomputable def oneMulEqOfMulOneEq (h : MulStruct p .const q i) : MulStruct .const p q i :=
  oneMulEqSymm (MulStruct.assoc' (MulStruct.oneMul p i) h (MulStruct.mulOne p i))

noncomputable def mulOneEqOfOneMulEq (h : MulStruct .const p q i) : MulStruct p .const q i :=
  mulOneEqSymm (MulStruct.assoc h (MulStruct.mulOne p i) (MulStruct.oneMul p i))

noncomputable def mulOneEqTrans (h : MulStruct p .const q i) (h' : MulStruct q .const r i) :
    MulStruct p .const r i :=
  MulStruct.assoc (MulStruct.oneMul p i) h (oneMulEqOfMulOneEq h')

noncomputable def oneMulEqTrans (h : MulStruct .const p q i) (h' : MulStruct .const q r i) :
    MulStruct .const p r i :=
  MulStruct.assoc' h (MulStruct.mulOne p i) (mulOneEqOfOneMulEq h')

end Mul

section Horn

variable [KanComplex X]

/-- Filling a `Λ[2, 0]`-horn given the edges `0 → 1` and `0 → 2`. -/
lemma exists_fill₂₀ (a b : Δ[1] ⟶ X) (w : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b) :
    ∃ σ : Δ[2] ⟶ X, stdSimplex.δ 2 ≫ σ = a ∧ stdSimplex.δ 1 ≫ σ = b := by
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (horn₂₀.isPushout.{u}.desc a b w)
  refine ⟨σ, ?_, ?_⟩
  · rw [← horn.ι_ι 0 2 (by simp), Category.assoc, ← hσ]
    exact horn₂₀.isPushout.inl_desc _ _ _
  · rw [← horn.ι_ι 0 1 (by simp), Category.assoc, ← hσ]
    exact horn₂₀.isPushout.inr_desc _ _ _

/-- Filling a `Λ[2, 1]`-horn given the edges `0 → 1` and `1 → 2`. -/
lemma exists_fill₂₁ (a c : Δ[1] ⟶ X) (w : stdSimplex.δ 0 ≫ a = stdSimplex.δ 1 ≫ c) :
    ∃ σ : Δ[2] ⟶ X, stdSimplex.δ 2 ≫ σ = a ∧ stdSimplex.δ 0 ≫ σ = c := by
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (horn₂₁.isPushout.{u}.desc a c w)
  refine ⟨σ, ?_, ?_⟩
  · rw [← horn.ι_ι 1 2 (by simp), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inl_desc _ _ _
  · rw [← horn.ι_ι 1 0 (by simp), Category.assoc, ← hσ]
    exact horn₂₁.isPushout.inr_desc _ _ _

end Horn

section Zero

lemma δ₁σ₀ : (stdSimplex.δ 1 ≫ stdSimplex.σ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex.{u} (i := (0 : Fin 1))

lemma δ₀σ₀ : (stdSimplex.δ 0 ≫ stdSimplex.σ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex.{u} (i := (0 : Fin 1))

lemma δ₀δ₀ : (stdSimplex.δ 0 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
    stdSimplex.δ 0 ≫ stdSimplex.δ 1 :=
  CosimplicialObject.δ_comp_δ_self stdSimplex.{u} (i := (0 : Fin 2))

lemma δ₁δ₀ : (stdSimplex.δ 1 ≫ stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
    stdSimplex.δ 0 ≫ stdSimplex.δ 2 :=
  (CosimplicialObject.δ_comp_δ stdSimplex.{u} (i := (0 : Fin 2)) (j := 1) (by decide)).symm

variable [KanComplex X] {f g h : X.PtSimplex 0 x}

/-- Symmetry in degree `0`, by filling a `Λ[2, 0]`-horn. -/
noncomputable def relStructZeroSymm (r : RelStruct f g 0) : RelStruct g f 0 := by
  have w : stdSimplex.δ 1 ≫ r.map = stdSimplex.δ 1 ≫ stdSimplex.σ 0 ≫ g.map := by
    refine r.δ_succ_map.trans ?_
    rw [← Category.assoc, δ₁σ₀, Category.id_comp]
  let σ := (exists_fill₂₀ _ _ w).choose
  have hσ := (exists_fill₂₀ _ _ w).choose_spec
  exact {
    map := stdSimplex.δ 0 ≫ σ
    δ_castSucc_map := by
      change stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ σ = g.map
      rw [← Category.assoc, δ₀δ₀, Category.assoc, hσ.2, ← Category.assoc, δ₀σ₀,
        Category.id_comp]
    δ_succ_map := by
      change stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ σ = f.map
      rw [← Category.assoc, δ₁δ₀, Category.assoc, hσ.1]
      exact r.δ_castSucc_map
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by exfalso; revert hj; fin_cases j <;> decide }

lemma δ₁δ₁ : (stdSimplex.δ 1 ≫ stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
    stdSimplex.δ 1 ≫ stdSimplex.δ 2 :=
  (CosimplicialObject.δ_comp_δ_self stdSimplex.{u} (i := (1 : Fin 2)))

/-- Transitivity in degree `0`, by filling a `Λ[2, 1]`-horn. -/
noncomputable def relStructZeroTrans (r : RelStruct f g 0) (r' : RelStruct g h 0) :
    RelStruct f h 0 := by
  have w : stdSimplex.δ 0 ≫ r'.map = stdSimplex.δ 1 ≫ r.map :=
    r'.δ_castSucc_map.trans r.δ_succ_map.symm
  let σ := (exists_fill₂₁ _ _ w).choose
  have hσ := (exists_fill₂₁ _ _ w).choose_spec
  exact {
    map := stdSimplex.δ 1 ≫ σ
    δ_castSucc_map := by
      change stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ σ = f.map
      rw [← Category.assoc, ← δ₀δ₀, Category.assoc, hσ.2]
      exact r.δ_castSucc_map
    δ_succ_map := by
      change stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ σ = h.map
      rw [← Category.assoc, δ₁δ₁, Category.assoc, hσ.1]
      exact r'.δ_succ_map
    δ_map_of_lt := fun j hj => absurd hj (Fin.not_lt_zero _)
    δ_map_of_gt := fun j hj => by exfalso; revert hj; fin_cases j <;> decide }

end Zero

namespace Rel

variable [KanComplex X]

/-- Symmetry of `RelStruct · · i`. -/
noncomputable def symm {p q : X.PtSimplex n x} {i : Fin (n + 1)} (h : RelStruct p q i) :
    RelStruct q p i := by
  obtain _ | n := n
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact relStructZeroSymm h
  · apply Nonempty.some
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · exact ⟨relStructCastSuccEquivMulStruct.symm
        (oneMulEqSymm (relStructCastSuccEquivMulStruct (i := 0) h))⟩
    · exact ⟨relStructSuccEquivMulStruct.symm (mulOneEqSymm (relStructSuccEquivMulStruct h))⟩

/-- Transitivity of `RelStruct · · i`. -/
noncomputable def trans {p q r : X.PtSimplex n x} {i : Fin (n + 1)} (h : RelStruct p q i)
    (h' : RelStruct q r i) : RelStruct p r i := by
  obtain _ | n := n
  · obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact relStructZeroTrans h h'
  · apply Nonempty.some
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · exact ⟨relStructCastSuccEquivMulStruct.symm
        (oneMulEqTrans (relStructCastSuccEquivMulStruct (i := 0) h)
          (relStructCastSuccEquivMulStruct (i := 0) h'))⟩
    · exact ⟨relStructSuccEquivMulStruct.symm
        (mulOneEqTrans (relStructSuccEquivMulStruct h') (relStructSuccEquivMulStruct h))⟩

noncomputable def succ {p q : X.PtSimplex n x} {i : Fin n} (h : RelStruct p q i.castSucc) :
    RelStruct p q i.succ := by
  obtain _ | n := n
  · exact i.elim0
  · exact relStructSuccEquivMulStruct.symm
      (mulOneEqOfOneMulEq (relStructCastSuccEquivMulStruct (symm h)))

noncomputable def ofSucc {p q : X.PtSimplex n x} {i : Fin n} (h : RelStruct p q i.succ) :
    RelStruct p q i.castSucc := by
  obtain _ | n := n
  · exact i.elim0
  · exact relStructCastSuccEquivMulStruct.symm
      (oneMulEqOfMulOneEq (relStructSuccEquivMulStruct (symm h)))

/-- Every `RelStruct · · i` gives `RelStruct · · 0`. -/
noncomputable def toZero {p q : X.PtSimplex n x} {i : Fin (n + 1)} (h : RelStruct p q i) :
    RelStruct₀ p q := by
  induction i using Fin.induction with
  | zero => exact h
  | succ i hi => exact hi (ofSucc h)

/-- `RelStruct · · 0` gives every `RelStruct · · i`. -/
noncomputable def ofZero {p q : X.PtSimplex n x} (h : RelStruct₀ p q) (i : Fin (n + 1)) :
    RelStruct p q i := by
  induction i using Fin.induction with
  | zero => exact h
  | succ i hi => exact succ hi

end Rel

namespace Mul

variable [KanComplex X] {i : Fin (n + 1)}

/-- Uniqueness of products up to `RelStruct₀`. -/
noncomputable def unique {p₀₁ p₁₂ p₀₂ p₀₁' p₁₂' p₀₂' : X.PtSimplex (n + 1) x}
    (h : MulStruct p₀₁ p₁₂ p₀₂ i) (h' : MulStruct p₀₁' p₁₂' p₀₂' i)
    (h₀₁ : RelStruct₀ p₀₁ p₀₁') (h₁₂ : RelStruct₀ p₁₂ p₁₂') : RelStruct₀ p₀₂ p₀₂' :=
  Rel.toZero (relStructSuccEquivMulStruct.symm
    (MulStruct.assoc h' (relStructSuccEquivMulStruct (Rel.ofZero h₁₂ i.succ))
      (MulStruct.assoc (relStructSuccEquivMulStruct (Rel.ofZero (Rel.symm h₀₁) i.succ))
        (MulStruct.oneMul p₁₂ i) h)))

variable (x) in
/-- A pointed simplex from an `(n+1)`-simplex all of whose faces are constant. -/
@[simps]
def ptMk (f : Δ[n + 1] ⟶ X) (hf : ∀ j, stdSimplex.δ j ≫ f = SSet.const x) :
    X.PtSimplex (n + 1) x where
  map := f
  comm := boundary.hom_ext fun j => by
    rw [← Category.assoc, boundary.ι_ι, hf, Subcomplex.ofSimplex_ι, comp_const, comp_const]

variable (p q : X.PtSimplex (n + 1) x) in
/-- Products exist. -/
lemma nonempty (i : Fin (n + 1)) :
    ∃ r : X.PtSimplex (n + 1) x, Nonempty (MulStruct p q r i) := by
  let α (j : Fin (n + 3)) : X.PtSimplex (n + 1) x :=
    if j = i.castSucc.castSucc then q else if j = i.succ.succ then p else .const
  have hα₀ (j : Fin (n + 3)) (hj : j < i.castSucc.castSucc) : α j = .const := by
    simp only [α]
    rw [ite_eq_right, ite_eq_right]
    all_goals
      simp [Fin.ext_iff, Fin.lt_def] at hj ⊢
      omega
  have hα₁ : α i.castSucc.castSucc = q := ite_eq_left rfl
  have hα₂ : α i.succ.succ = p := by
    have : i.succ.succ ≠ i.castSucc.castSucc := by simp [Fin.ext_iff]; omega
    simp only [α, ite_eq_right this, ite_eq_left]
  have hα₃ (j : Fin (n + 3)) (hj : i.succ.succ < j) : α j = .const := by
    simp only [α]
    rw [ite_eq_right, ite_eq_right]
    all_goals
      simp [Fin.ext_iff, Fin.lt_def] at hj ⊢
      omega
  have hc : horn.IsCompatible (i := i.succ.castSucc) (fun j _ => (α j).map) := by
    rw [horn.isCompatible_iff]
    intro j k _ _ _
    rw [δ_map, δ_map]
  let γ := hc.liftOfKanComplex
  have hγ (j : Fin (n + 3)) (hj : j ≠ i.succ.castSucc) : stdSimplex.δ j ≫ γ = (α j).map :=
    hc.δ_liftOfKanComplex j hj
  refine ⟨ptMk x (stdSimplex.δ i.succ.castSucc ≫ γ) ?_, ⟨?_⟩⟩
  · intro j
    rw [← Fin.succ_castSucc]
    by_cases hj : j ≤ i.castSucc
    · rw [← Category.assoc, CosimplicialObject.δ_comp_δ _ hj, Category.assoc,
        hγ _ (by simp [Fin.ext_iff, Fin.le_iff_val_le_val] at hj ⊢; omega), δ_map]
    · have hj' : i.succ ≤ j := by
        simp [Fin.le_iff_val_le_val] at hj ⊢; omega
      rw [Fin.succ_castSucc, ← Category.assoc,
        ← CosimplicialObject.δ_comp_δ _ hj', Category.assoc,
        hγ _ (by simp [Fin.ext_iff, Fin.le_iff_val_le_val] at hj ⊢; omega), δ_map]
  · exact {
      map := γ
      δ_succ_succ_map := by
        rw [hγ _ (fun h => by simp [Fin.ext_iff] at h), hα₂]
      δ_castSucc_castSucc_map := by
        rw [hγ _ (fun h => by simp [Fin.ext_iff] at h), hα₁]
      δ_succ_castSucc_map := by
        change stdSimplex.δ i.castSucc.succ ≫ γ = stdSimplex.δ i.succ.castSucc ≫ γ
        rw [Fin.succ_castSucc]
      δ_map_of_lt := fun j hj => by
        rw [hγ, hα₀ _ hj, RelativeMorphism.const_map]
        rintro rfl
        simp [Fin.lt_def] at hj
      δ_map_of_gt := fun j hj => by
        rw [hγ, hα₃ _ hj, RelativeMorphism.const_map]
        rintro rfl
        simp [Fin.lt_def] at hj }

variable (p : X.PtSimplex (n + 1) x) in
/-- Left inverses exist. -/
lemma exists_left_inverse (i : Fin (n + 1)) :
    ∃ q : X.PtSimplex (n + 1) x, Nonempty (MulStruct q p .const i) := by
  let α (j : Fin (n + 3)) : X.PtSimplex (n + 1) x :=
    if j = i.castSucc.castSucc then p else .const
  have hα₀ : α i.castSucc.castSucc = p := ite_eq_left rfl
  have hα₁ (j : Fin (n + 3)) (hj : j ≠ i.castSucc.castSucc) : α j = .const := ite_eq_right hj
  have hc : horn.IsCompatible (i := i.succ.succ) (fun j _ => (α j).map) := by
    rw [horn.isCompatible_iff]
    intro j k _ _ _
    rw [δ_map, δ_map]
  let γ := hc.liftOfKanComplex
  have hγ (j : Fin (n + 3)) (hj : j ≠ i.succ.succ) : stdSimplex.δ j ≫ γ = (α j).map :=
    hc.δ_liftOfKanComplex j hj
  refine ⟨ptMk x (stdSimplex.δ i.succ.succ ≫ γ) ?_, ⟨?_⟩⟩
  · intro j
    by_cases hj : j ≤ i.succ
    · rw [← Category.assoc, CosimplicialObject.δ_comp_δ _ hj, Category.assoc,
        hγ _ (by simp [Fin.ext_iff, Fin.le_iff_val_le_val] at hj ⊢; omega), δ_map]
    · have hj' : i.succ.succ ≤ j.castSucc := by
        simp [Fin.le_iff_val_le_val] at hj ⊢; omega
      rw [← Category.assoc, ← CosimplicialObject.δ_comp_δ'' _ hj', Category.assoc,
        hγ _ (by simp [Fin.ext_iff, Fin.le_iff_val_le_val] at hj ⊢; omega), δ_map]
  · exact {
      map := γ
      δ_castSucc_castSucc_map := by
        rw [hγ _ (fun h => by simp [Fin.ext_iff] at h; omega), hα₀]
      δ_succ_castSucc_map := by
        rw [hγ _ (fun h => by simp [Fin.ext_iff] at h), hα₁ _ (by simp [Fin.ext_iff])]
      δ_succ_succ_map := rfl
      δ_map_of_lt := fun j hj => by
        simp [Fin.lt_def] at hj
        rw [hγ, hα₁, RelativeMorphism.const_map]
        all_goals simp [Fin.ext_iff]; omega
      δ_map_of_gt := fun j hj => by
        simp [Fin.lt_def] at hj
        rw [hγ, hα₁, RelativeMorphism.const_map]
        all_goals simp [Fin.ext_iff]; omega }

end Mul

end KanCx

end StableAdams.GammaSpaceHomotopyTheory
