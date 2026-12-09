module

public import StableAdams.CategoryTheory.Monad.CosimplicialResolution

@[expose] public section

/-!
# Comparison of monad resolutions along a functor

For a functor `F : C ⥤ D` and monads `T` on `C`, `T'` on `D`, a **comparison** `λ : F ∘ T ⟶ T' ∘ F` compatible with
the units and multiplications (`MonadCompare`) induces:

* `pwL n X : F (Tⁿ X) ⟶ T'ⁿ (F X)` (`λ` on the outermost factor, recursively), natural in `X` (`pwL_natural`);
* **compatibility with every monotone action** `wordMap` (`wordMap_compare`), hence a map of cosimplicial objects
  `resCompare : F ∘ resolution T X ⟶ resolution T' (F X)` (`resCompare`), compatible with the coaugmentations
  (`coaug_compare`) and natural in `X` (`resCompare_natural`);
* isomorphisms when `λ` is objectwise an isomorphism (`isIso_pwL`, `isIso_resCompare`).

This is the coefficient/universe comparison of Bousfield–Kan resolutions used to identify the completion of the
paper's Γ-space models with the canonical completion.
-/

open CategoryTheory

noncomputable section

universe v₁ u₁ v₂ u₂

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

open StableAdams.ArithmeticFractureSquare.MonadResolution

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) (T : Monad C) (T' : Monad D)

/-- **A comparison of monads along `F`.** -/
structure MonadCompare where
  /-- the comparison `F (T X) ⟶ T' (F X)` -/
  lam : ∀ X : C, F.obj (T.obj X) ⟶ T'.obj (F.obj X)
  nat : ∀ {X Y : C} (φ : X ⟶ Y), F.map (T.map φ) ≫ lam Y = lam X ≫ T'.map (F.map φ)
  eta : ∀ X : C, F.map (MonadResolution.eta T X) ≫ lam X = MonadResolution.eta T' (F.obj X)
  mu : ∀ X : C, F.map (MonadResolution.mu T X) ≫ lam X =
    lam (T.obj X) ≫ T'.map (lam X) ≫ MonadResolution.mu T' (F.obj X)

namespace MonadCompare

variable {F T T'} (M : MonadCompare F T T')

/-- `F (Tⁿ X) ⟶ T'ⁿ (F X)`. -/
def pwL : (n : ℕ) → (X : C) → F.obj (pw T n X) ⟶ pw T' n (F.obj X)
  | 0, _ => 𝟙 _
  | n + 1, X => M.lam (pw T n X) ≫ T'.map (pwL n X)

theorem pwL_zero (X : C) : M.pwL 0 X = 𝟙 _ := rfl

theorem pwL_succ (n : ℕ) (X : C) : M.pwL (n + 1) X = M.lam (pw T n X) ≫ T'.map (M.pwL n X) := rfl

/-- **Naturality** of `pwL`. -/
theorem pwL_natural (n : ℕ) {X Y : C} (φ : X ⟶ Y) :
    F.map (pwMap T n φ) ≫ M.pwL n Y = M.pwL n X ≫ pwMap T' n (F.map φ) := by
  induction n with
  | zero => simp only [pwL_zero, Category.comp_id, Category.id_comp]; rfl
  | succ n ih =>
    rw [pwL_succ, pwL_succ]
    change F.map (T.map (pwMap T n φ)) ≫ M.lam _ ≫ T'.map (M.pwL n Y) =
      (M.lam _ ≫ T'.map (M.pwL n X)) ≫ T'.map (pwMap T' n (F.map φ))
    rw [← Category.assoc, M.nat, Category.assoc, Category.assoc, ← T'.map_comp, ← T'.map_comp, ih]

variable (X : C)

/-- **Compatibility with every monotone action.** -/
theorem wordMap_compare {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) :
    F.map (wordMap T X a b f hf) ≫ M.pwL b X = M.pwL a X ≫ wordMap T' (F.obj X) a b f hf := by
  suffices H : ∀ n a b, a + b = n → ∀ (f : Fin a → Fin b) (hf : Monotone f),
      F.map (wordMap T X a b f hf) ≫ M.pwL b X = M.pwL a X ≫ wordMap T' (F.obj X) a b f hf from
    H _ a b rfl f hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn f hf
  rcases b with _ | b
  · rcases a with _ | a
    · simp only [wordMap_zero_zero, F.map_id, Category.id_comp, Category.comp_id]
    · exact (f 0).elim0
  by_cases H : ∀ i, f i ≠ 0
  · rw [wordMap_of_forall_ne T X f hf H, wordMap_of_forall_ne T' (F.obj X) f hf H, F.map_comp, pwL_succ,
      Category.assoc, ← Category.assoc (F.map (MonadResolution.eta T _)), M.eta]
    change _ ≫ T'.η.app _ ≫ _ = _
    rw [← T'.η.naturality, ← Category.assoc, ← Category.assoc]
    change (F.map _ ≫ M.pwL b X) ≫ _ = _
    rw [ih (a + b) (by omega) a b rfl]
    simp only [Category.assoc]
    rfl
  push Not at H
  obtain ⟨i, hi⟩ := H
  rcases a with _ | a
  · exact i.elim0
  have h0 : f 0 = 0 := eq_zero_of_monotone hf hi
  rw [wordMap_of_eq_zero T X f hf h0, wordMap_of_eq_zero T' (F.obj X) f hf h0, F.map_comp, pwL_succ,
    Category.assoc, ← Category.assoc (F.map (MonadResolution.mu T _)), M.mu]
  have hμ : MonadResolution.mu T' (F.obj (pw T b X)) ≫ T'.map (M.pwL b X) =
      T'.map (T'.map (M.pwL b X)) ≫ MonadResolution.mu T' (pw T' b (F.obj X)) :=
    (mu_naturality T' (M.pwL b X)).symm
  simp only [Category.assoc]
  rw [hμ, ← T'.map_comp_assoc]
  change F.map (T.map _) ≫ M.lam (pw T (b + 1) X) ≫ T'.map (M.pwL (b + 1) X) ≫ _ = _
  rw [← Category.assoc, M.nat, Category.assoc, ← T'.map_comp_assoc,
    ih (a + (b + 1)) (by omega) a (b + 1) rfl, pwL_succ, Category.assoc, T'.map_comp_assoc]

/-- **The comparison of resolutions**, `F ∘ resolution T X ⟶ resolution T' (F X)`. -/
def resCompare : resolution T X ⋙ F ⟶ resolution T' (F.obj X) where
  app x := M.pwL (x.len + 1) X
  naturality _ _ α := M.wordMap_compare X _ α.toOrderHom.monotone

theorem resCompare_app (x : SimplexCategory) : (M.resCompare X).app x = M.pwL (x.len + 1) X := rfl

/-- **Compatibility with the coaugmentations.** -/
theorem coaug_compare (x : SimplexCategory) :
    F.map (coaug T X x) ≫ M.pwL (x.len + 1) X = coaug T' (F.obj X) x := by
  have h := M.wordMap_compare X (Fin.elim0 : Fin 0 → Fin (x.len + 1)) (monotone_elim0 _)
  rw [pwL_zero, Category.id_comp] at h
  exact h

/-- **Naturality of the comparison of resolutions.** -/
theorem resCompare_natural {Y : C} (φ : X ⟶ Y) :
    Functor.whiskerRight (resolutionMap T φ) F ≫ M.resCompare Y =
      M.resCompare X ≫ resolutionMap T' (F.map φ) := by
  ext x
  exact M.pwL_natural (x.len + 1) φ

/-- **Isomorphisms**: if `λ` is objectwise invertible, so is every `pwL`. -/
theorem isIso_pwL (h : ∀ Y : C, IsIso (M.lam Y)) (n : ℕ) : IsIso (M.pwL n X) := by
  induction n with
  | zero => rw [pwL_zero]; infer_instance
  | succ n ih => rw [pwL_succ]; infer_instance

theorem isIso_resCompare (h : ∀ Y : C, IsIso (M.lam Y)) : IsIso (M.resCompare X) := by
  have : ∀ x, IsIso ((M.resCompare X).app x) := fun x => M.isIso_pwL X h _
  exact NatIso.isIso_of_isIso_app _

end MonadCompare

end StableAdams.ArithmeticFractureSquare.ModP.Et
