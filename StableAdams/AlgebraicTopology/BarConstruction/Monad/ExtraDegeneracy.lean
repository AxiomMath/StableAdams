module

public import StableAdams.AlgebraicTopology.BarConstruction.Monad.Functoriality
public import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The augmented bar `B(D, D, X) → X` and its extra degeneracy

The comparison bar whose `q`-th row is
`D^{q+1} X` is contracted by inserting the monad unit at the augmented end:

* `freeMod D`: the free-algebra functor `C ⥤ D-Alg` with action `μ` (all structure maps are
  algebra maps), `selfMod D = freeMod D ⋙ forget`; `Act_self`: the two-sided action on
  `B(D, D, X)` is the block multiplication with the `F` slot as outermost letter;
* `augBar X`: the augmented simplicial object `B(D, D, X) → X` (augmentation: absorb all letters
  into `X`);
* `extraDeg X`: its extra degeneracy `s = η` at the outermost (augmented) end, `s' = η_X`.
-/

open CategoryTheory Opposite Simplicial

universe v₁ u₁ v₂ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar

variable {C : Type u₁} [Category.{v₁} C] (D : Monad C)

/-- The free-algebra functor as a right `D`-module, with action `μ`. -/
def freeMod : RMod D D.Algebra where
  F := D.free
  ρ c := ⟨mu D c, map_mu_mu D c⟩
  nat f := Monad.Algebra.Hom.ext (mu_nat D f).symm
  unit c := Monad.Algebra.Hom.ext (map_eta_mu D c)
  assoc c := Monad.Algebra.Hom.ext (map_mu_mu D c)

/-- The monad itself as a right module over itself: `B(D, D, X) = bar X (selfMod D)`. -/
def selfMod : RMod D C := (freeMod D).comp D.forget

lemma selfMod_F_obj (c : C) : (selfMod D).F.obj c = D.obj c := rfl
lemma selfMod_F_map {c c' : C} (f : c ⟶ c') : (selfMod D).F.map f = D.map f := rfl
lemma selfMod_ρ (c : C) : (selfMod D).ρ c = mu D c := rfl

variable {D} (X : D.Algebra)

lemma mono_cons {q p : ℕ} {g : Fin q → Fin (p + 2)} (hg : Monotone g) :
    Monotone (Fin.cons 0 g : Fin (q + 1) → Fin (p + 2)) := by
  intro a b hab
  induction a using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ a =>
    induction b using Fin.cases with
    | zero => exact absurd hab (by simp)
    | succ b =>
      simp only [Fin.cons_succ]
      exact hg (Fin.succ_le_succ_iff.1 hab)

/-- **On `B(D, D, X)` the action is block multiplication** with the `F` slot outermost. -/
theorem Act_self : ∀ (q p : ℕ) (g : Fin q → Fin (p + 2)),
    Act X (selfMod D) q p g = M X (q + 1) (p + 1) (Fin.cons 0 g)
  | 0, p, g => by
    rw [M_succ_succ_of_eq X 0 p _ rfl]
    change D.map (up D p X.A) = D.map (up D (p + 1) X.A) ≫ mu D _
    rw [up_succ, D.map_comp, Category.assoc, map_eta_mu, Category.comp_id]
  | q + 1, p, g => by
    rw [M_succ_succ_of_eq X (q + 1) p _ rfl]
    by_cases h0 : g 0 = 0
    · rw [Act_succ_of_eq X _ q p g h0, Act_self q p, selfMod_ρ,
        M_succ_succ_of_eq X q p (fun i => (Fin.cons 0 g : Fin (q + 2) → Fin (p + 2)) i.succ)
          (by simpa using h0), M_succ_succ_of_eq X q p _ rfl, D.map_comp, Category.assoc,
        map_mu_mu, ← Category.assoc, ← mu_nat, Category.assoc]
      rfl
    · rw [Act_succ_of_ne X _ q p g h0,
        M_succ_succ_of_ne X q p (fun i => (Fin.cons 0 g : Fin (q + 2) → Fin (p + 2)) i.succ)
          (by simpa using h0), D.map_comp, Category.assoc, map_eta_mu, Category.comp_id]
      rfl

/-- The augmentation `D^{q+1} X ⟶ X`: absorb every letter into `X`. -/
def augApp (q : ℕ) : D.obj (pw D q X.A) ⟶ X.A := M X (q + 1) 0 (fun _ => 0)

lemma augApp_nat {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) :
    (bar X (selfMod D)).map θ.op ≫ augApp X p = augApp X q := by
  rw [bar_map, Act_self]
  show M X (q + 1) (p + 1) (Fin.cons 0 (jy θ)) ≫ M X (p + 1) 0 (fun _ => 0) =
    M X (q + 1) 0 (fun _ => 0)
  rw [M_comp X _ _ _ _ _ (mono_cons (jy_mono θ)) (fun _ _ _ => le_rfl)]
  exact M_subsingleton X _ _

/-- **The augmented bar** `B(D, D, X) → X`. -/
def augBar : SimplicialObject.Augmented C where
  left := bar X (selfMod D)
  right := X.A
  hom :=
    { app := fun n => augApp X n.unop.len
      naturality := fun n n' θ => by
        change _ ≫ augApp X _ = augApp X _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact augApp_nat X (p := n'.unop.len) (q := n.unop.len) θ.unop }

/-! ### The extra degeneracy -/

/-- `#{k | θ k ≤ i}` from a characterization of the down-set. -/
lemma jyv_eq_of {p q : ℕ} (θ : SimplexCategory.mk p ⟶ SimplexCategory.mk q) (i : Fin q) (v : ℕ)
    (h : ∀ k : Fin (p + 1), θ.toOrderHom k ≤ i.castSucc ↔ k.val < v) (hv : v ≤ p + 1) :
    jyv θ i = v := by
  rw [jyv, Finset.filter_congr (fun k _ => h k), Fin.card_filter_val_lt]
  exact min_eq_right hv

lemma jy_δ_val {n : ℕ} (j : Fin (n + 2)) (i : Fin (n + 1)) :
    (jy (SimplexCategory.δ j) i).val = if i.val < j.val then i.val + 1 else i.val := by
  rw [jy_val]
  refine jyv_eq_of _ i _ (fun k => ?_) (by split_ifs <;> omega)
  change j.succAbove k ≤ i.castSucc ↔ _
  rw [Fin.le_def, Fin.val_castSucc]
  by_cases hk : k.castSucc < j
  · rw [Fin.succAbove_of_castSucc_lt j k hk]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc j k (not_lt.1 hk)]
    rw [Fin.lt_def, Fin.val_castSucc] at hk
    simp only [Fin.val_succ]
    split_ifs <;> omega

lemma jy_σ_val {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (jy (SimplexCategory.σ j) i).val = if i.val < j.val then i.val + 1 else i.val + 2 := by
  rw [jy_val]
  refine jyv_eq_of _ i _ (fun k => ?_) (by split_ifs <;> omega)
  change j.predAbove k ≤ i.castSucc ↔ _
  rw [Fin.le_def, Fin.val_castSucc]
  by_cases hk : k ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc j k hk, Fin.coe_castPred]
    rw [Fin.le_def, Fin.val_castSucc] at hk
    split_ifs <;> omega
  · rw [Fin.predAbove_of_castSucc_lt j k (not_le.1 hk), Fin.val_pred]
    rw [Fin.le_def, Fin.val_castSucc] at hk
    split_ifs <;> omega

lemma ext_of_lt {p r : ℕ} (k : Fin p → Fin (r + 1)) (s : Fin (p + 1)) (h : s.val < p) :
    ext k s = k ⟨s.val, h⟩ := dite_eq_left h

lemma ext_of_not_lt {p r : ℕ} (k : Fin p → Fin (r + 1)) (s : Fin (p + 1)) (h : ¬ s.val < p) :
    ext k s = Fin.last r := dite_eq_right h

/-- The shift `i ↦ i + 1`: inserting the unit as the new outermost letter. -/
def sh (n : ℕ) : Fin (n + 1) → Fin (n + 3) := fun i => ⟨i.val + 1, by omega⟩

lemma sh_val (n : ℕ) (i : Fin (n + 1)) : (sh n i).val = i.val + 1 := rfl

lemma mono_sh (n : ℕ) : Monotone (sh n) := fun a b hab => by
  rw [Fin.le_def, sh_val, sh_val]; exact Nat.succ_le_succ hab

lemma eta_eq_M (n : ℕ) : eta D (pw D (n + 1) X.A) = M X (n + 1) (n + 2) (sh n) := by
  rw [M_eta_of_ne X (n + 1) (n + 1) _ (fun i e => by
    have := congrArg Fin.val e; rw [sh_val] at this; simp at this)]
  have : dec (sh n) = Fin.castSucc := funext fun i => by ext; simp [sh]
  rw [this, M_id, Category.id_comp]

lemma δ_self {n : ℕ} (j : Fin (n + 2)) :
    (bar X (selfMod D)).δ j = M X (n + 2) (n + 1) (Fin.cons 0 (jy (SimplexCategory.δ j))) :=
  Act_self X _ _ _

lemma σ_self {n : ℕ} (j : Fin (n + 1)) :
    (bar X (selfMod D)).σ j = M X (n + 1) (n + 2) (Fin.cons 0 (jy (SimplexCategory.σ j))) :=
  Act_self X _ _ _

/-- **The extra degeneracy of `B(D, D, X) → X`**: the unit inserted at the augmented end. -/
def extraDeg : (augBar X).ExtraDegeneracy where
  s' := eta D X.A
  s n := eta D (pw D (n + 1) X.A)
  s'_comp_ε := by
    change eta D X.A ≫ augApp X 0 = 𝟙 _
    rw [augApp, M_succ_zero, M_zero, up_zero, D.map_id, Category.id_comp]
    exact eta_alg D X
  s₀_comp_δ₁ := by
    change eta D (pw D 1 X.A) ≫ (bar X (selfMod D)).δ 1 = augApp X 0 ≫ eta D X.A
    rw [eta_eq_M, δ_self]
    show M X 1 2 (sh 0) ≫ M X 2 1 (Fin.cons 0 (jy (SimplexCategory.δ (1 : Fin 2)))) =
      M X 1 0 (fun _ => 0) ≫ eta D X.A
    rw [M_comp X _ _ _ _ _ (mono_sh 0) (mono_cons (jy_mono _))]
    have e : eta D X.A = M X 0 1 (fun a => a.elim0) := by
      rw [M_zero, up_succ, up_zero, Category.id_comp]
    rw [e, M_comp X _ _ _ _ _ (fun _ _ _ => le_rfl) (mono_fin0 _)]
    refine M_congr X (funext fun i => Fin.ext ?_)
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rw [ext_of_lt _ _ (by rw [sh_val]; omega), ext_of_not_lt _ _ (by simp)]
    change (jy (SimplexCategory.δ (1 : Fin 2)) 0).val = _
    rw [jy_δ_val]; simp
  s_comp_δ₀ n := by
    change eta D (pw D (n + 1) X.A) ≫ (bar X (selfMod D)).δ 0 = 𝟙 _
    rw [eta_eq_M, δ_self]
    show M X (n + 1) (n + 2) (sh n) ≫
      M X (n + 2) (n + 1) (Fin.cons 0 (jy (SimplexCategory.δ (0 : Fin (n + 2))))) = 𝟙 _
    rw [M_comp X _ _ _ _ _ (mono_sh n) (mono_cons (jy_mono _))]
    rw [show (fun i => ext (Fin.cons 0 (jy (SimplexCategory.δ (0 : Fin (n + 2)))) :
        Fin (n + 2) → Fin (n + 2)) (sh n i)) = Fin.castSucc from funext fun i => Fin.ext (by
      rw [ext_of_lt _ _ (by rw [sh_val]; omega)]
      change (jy (SimplexCategory.δ (0 : Fin (n + 2))) i).val = _
      rw [jy_δ_val]; simp)]
    exact M_id X _
  s_comp_δ n i := by
    change eta D (pw D (n + 2) X.A) ≫ (bar X (selfMod D)).δ i.succ =
      (bar X (selfMod D)).δ i ≫ eta D (pw D (n + 1) X.A)
    rw [eta_eq_M, eta_eq_M, δ_self, δ_self]
    show M X (n + 2) (n + 3) (sh (n + 1)) ≫
        M X (n + 3) (n + 2) (Fin.cons 0 (jy (SimplexCategory.δ i.succ))) =
      M X (n + 2) (n + 1) (Fin.cons 0 (jy (SimplexCategory.δ i))) ≫ M X (n + 1) (n + 2) (sh n)
    rw [M_comp X _ _ _ _ _ (mono_sh _) (mono_cons (jy_mono _)),
      M_comp X _ _ _ _ _ (mono_cons (jy_mono _)) (mono_sh _)]
    refine M_congr X (funext fun l => Fin.ext ?_)
    rw [ext_of_lt _ _ (by rw [sh_val]; omega)]
    change (jy (SimplexCategory.δ i.succ) l).val = _
    rw [jy_δ_val]
    induction l using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, ext_of_lt _ _ (by simp), sh_val]
      simp
    | succ l =>
      rw [Fin.cons_succ]
      have hv := jy_δ_val i l
      by_cases hlt : (jy (SimplexCategory.δ i) l).val < n + 1
      · rw [ext_of_lt _ _ hlt, sh_val, hv]; simp only [Fin.val_succ]; split_ifs <;> omega
      · rw [ext_of_not_lt _ _ hlt, Fin.val_last]; rw [hv] at hlt; simp only [Fin.val_succ]
        split_ifs at hlt ⊢ <;> omega
  s_comp_σ n i := by
    change eta D (pw D (n + 1) X.A) ≫ (bar X (selfMod D)).σ i.succ =
      (bar X (selfMod D)).σ i ≫ eta D (pw D (n + 2) X.A)
    rw [eta_eq_M, eta_eq_M, σ_self, σ_self]
    show M X (n + 1) (n + 2) (sh n) ≫
        M X (n + 2) (n + 3) (Fin.cons 0 (jy (SimplexCategory.σ i.succ))) =
      M X (n + 1) (n + 2) (Fin.cons 0 (jy (SimplexCategory.σ i))) ≫ M X (n + 2) (n + 3) (sh (n + 1))
    rw [M_comp X _ _ _ _ _ (mono_sh _) (mono_cons (jy_mono _)),
      M_comp X _ _ _ _ _ (mono_cons (jy_mono _)) (mono_sh _)]
    refine M_congr X (funext fun l => Fin.ext ?_)
    rw [ext_of_lt _ _ (by rw [sh_val]; omega)]
    change (jy (SimplexCategory.σ i.succ) l).val = _
    rw [jy_σ_val]
    induction l using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, ext_of_lt _ _ (by simp), sh_val]
      simp
    | succ l =>
      rw [Fin.cons_succ]
      have hv := jy_σ_val i l
      by_cases hlt : (jy (SimplexCategory.σ i) l).val < n + 2
      · rw [ext_of_lt _ _ hlt, sh_val, hv]; simp only [Fin.val_succ]; split_ifs <;> omega
      · rw [ext_of_not_lt _ _ hlt, Fin.val_last]; rw [hv] at hlt; simp only [Fin.val_succ]
        split_ifs at hlt ⊢ <;> omega

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar
