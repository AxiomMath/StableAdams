module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The cosimplicial resolution of a monad

For a monad `T` and an object `X`, the objects `T^{n+1} X` form a cosimplicial object
coaugmented by `η_X : X ⟶ T X`. A monotone map `f : Fin a → Fin b` acts on `T^a X ⟶ T^b X`
by applying the block maps `θ_r` to the fibres of `f` (outermost `T` is position `0`); this is
`wordMap`, defined by recursion on the outermost positions. For a lax monoidal monad, the
iterated product maps `m^{(n+1)}` give a natural, coaugmentation-compatible map
`C_T^• X ⊗ C_T^• Y ⟶ C_T^• (X ⊗ Y)`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace StableAdams.ArithmeticFractureSquare.MonadResolution

variable {C : Type u} [Category.{v} C] (T : Monad C)

/-- `pw T n X = T^n X`, the outermost `T` being the last one applied. -/
@[reducible] def pw : ℕ → C → C
  | 0, X => X
  | n + 1, X => T.obj (pw n X)

/-- The unit `η_Y`, with its type stated through `T.obj`. -/
def eta (Y : C) : Y ⟶ T.obj Y := T.η.app Y

/-- The multiplication `μ_Y`, with its type stated through `T.obj`. -/
def mu (Y : C) : T.obj (T.obj Y) ⟶ T.obj Y := T.μ.app Y

@[reassoc]
lemma eta_naturality {Y Z : C} (φ : Y ⟶ Z) : φ ≫ eta T Z = eta T Y ≫ T.map φ :=
  T.η.naturality φ

@[reassoc]
lemma mu_naturality {Y Z : C} (φ : Y ⟶ Z) : T.map (T.map φ) ≫ mu T Z = mu T Y ≫ T.map φ :=
  T.μ.naturality φ

@[reassoc (attr := simp)]
lemma eta_mu (Y : C) : eta T (T.obj Y) ≫ mu T Y = 𝟙 _ := T.left_unit Y

@[reassoc (attr := simp)]
lemma map_eta_mu (Y : C) : T.map (eta T Y) ≫ mu T Y = 𝟙 _ := T.right_unit Y

@[reassoc]
lemma map_mu_mu (Y : C) : T.map (mu T Y) ≫ mu T Y = mu T (T.obj Y) ≫ mu T Y := T.assoc Y

/-- `pwMap T n φ = T^n φ`. -/
def pwMap : (n : ℕ) → {X Y : C} → (X ⟶ Y) → (pw T n X ⟶ pw T n Y)
  | 0, _, _, φ => φ
  | n + 1, _, _, φ => T.map (pwMap n φ)

@[simp]
lemma pwMap_id (n : ℕ) (X : C) : pwMap T n (𝟙 X) = 𝟙 (pw T n X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pwMap, ih]; exact T.map_id _

@[simp]
lemma pwMap_comp (n : ℕ) {X Y Z : C} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    pwMap T n (φ ≫ ψ) = pwMap T n φ ≫ pwMap T n ψ := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pwMap, ih]; exact T.map_comp _ _

lemma ne_zero_of_monotone {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)} (hf : Monotone f)
    (h : f 0 ≠ 0) (i : Fin (a + 1)) : f i ≠ 0 := fun hi =>
  h (le_antisymm (hi ▸ hf (Fin.zero_le i)) (Fin.zero_le _))

lemma eq_zero_of_monotone {a b : ℕ} {f : Fin (a + 1) → Fin (b + 1)} (hf : Monotone f)
    {i : Fin (a + 1)} (hi : f i = 0) : f 0 = 0 :=
  le_antisymm (hi ▸ hf (Fin.zero_le i)) (Fin.zero_le _)

lemma monotone_pred {a b : ℕ} {f : Fin a → Fin (b + 1)} (hf : Monotone f)
    (h : ∀ i, f i ≠ 0) : Monotone fun i => (f i).pred (h i) := fun _ _ hij =>
  (Fin.pred_le_pred_iff).2 (hf hij)

lemma monotone_elim0 (b : ℕ) : Monotone (Fin.elim0 : Fin 0 → Fin b) := fun i => i.elim0

lemma monotone_comp_succ {a b : ℕ} {f : Fin (a + 1) → Fin b} (hf : Monotone f) :
    Monotone (f ∘ Fin.succ) :=
  hf.comp Fin.strictMono_succ.monotone

/-- The action `T^a X ⟶ T^b X` of a monotone map `f : Fin a → Fin b`: on the fibre of each
target position it applies the iterated multiplication (or `η` for an empty fibre).
Recursion: if position `0` of the target has empty fibre, insert `η` outermost; otherwise the
outermost source `T` goes to position `0`, apply `T` to the rest and multiply. -/
def wordMap (X : C) : (a b : ℕ) → (f : Fin a → Fin b) → Monotone f → (pw T a X ⟶ pw T b X)
  | 0, 0, _, _ => 𝟙 X
  | _ + 1, 0, f, _ => (f 0).elim0
  | 0, b + 1, _, _ => wordMap X 0 b Fin.elim0 (monotone_elim0 _) ≫ eta T (pw T b X)
  | a + 1, b + 1, f, hf =>
    if h : f 0 = 0 then
      T.map (wordMap X a (b + 1) (f ∘ Fin.succ) (monotone_comp_succ hf)) ≫ mu T (pw T b X)
    else
      wordMap X (a + 1) b (fun i => (f i).pred (ne_zero_of_monotone hf h i))
          (monotone_pred hf _) ≫ eta T (pw T b X)
termination_by a b => (a, b)

variable (X : C)

lemma wordMap_congr {a b : ℕ} {f f' : Fin a → Fin b} (e : f = f') (hf : Monotone f)
    (hf' : Monotone f') : wordMap T X a b f hf = wordMap T X a b f' hf' := by
  subst e; rfl

@[simp]
lemma wordMap_zero_zero (f : Fin 0 → Fin 0) (hf : Monotone f) :
    wordMap T X 0 0 f hf = 𝟙 X := by
  rw [wordMap]

lemma wordMap_of_forall_ne {a b : ℕ} (f : Fin a → Fin (b + 1)) (hf : Monotone f)
    (h : ∀ i, f i ≠ 0) :
    wordMap T X a (b + 1) f hf =
      wordMap T X a b (fun i => (f i).pred (h i)) (monotone_pred hf h) ≫ eta T (pw T b X) := by
  rcases a with _ | a
  · rw [wordMap]
    congr 1
    exact wordMap_congr T X (funext fun i => i.elim0) _ _
  · rw [wordMap]
    split_ifs with h0
    exacts [absurd h0 (h 0), rfl]

lemma wordMap_of_eq_zero {a b : ℕ} (f : Fin (a + 1) → Fin (b + 1)) (hf : Monotone f)
    (h : f 0 = 0) :
    wordMap T X (a + 1) (b + 1) f hf =
      T.map (wordMap T X a (b + 1) (f ∘ Fin.succ) (monotone_comp_succ hf)) ≫
        mu T (pw T b X) := by
  rw [wordMap]
  split_ifs with h0
  exacts [rfl, absurd h h0]

/-- Functoriality: identities act by identities. -/
theorem wordMap_id (a : ℕ) : wordMap T X a a id monotone_id = 𝟙 (pw T a X) := by
  induction a with
  | zero => exact wordMap_zero_zero T X _ _
  | succ a ih =>
    rw [wordMap_of_eq_zero T X (id : Fin (a + 1) → Fin (a + 1)) monotone_id rfl,
      wordMap_of_forall_ne T X (id ∘ Fin.succ) (monotone_comp_succ monotone_id)
        (fun i => Fin.succ_ne_zero i)]
    have : wordMap T X a a (fun i => ((id ∘ Fin.succ) i).pred (Fin.succ_ne_zero i))
        (monotone_pred (monotone_comp_succ monotone_id) (fun i => Fin.succ_ne_zero i)) =
        𝟙 (pw T a X) := by
      rw [← ih]; exact wordMap_congr T X (funext fun i => Fin.pred_succ i) _ _
    rw [this, Category.id_comp]
    exact map_eta_mu T _

/-- Functoriality: composition of monotone maps acts by composition. -/
theorem wordMap_comp {a b c : ℕ} (f₁ : Fin a → Fin b) (f₂ : Fin b → Fin c)
    (h₁ : Monotone f₁) (h₂ : Monotone f₂) :
    wordMap T X a b f₁ h₁ ≫ wordMap T X b c f₂ h₂ = wordMap T X a c (f₂ ∘ f₁) (h₂.comp h₁) := by
  suffices H : ∀ n a b c, a + b + c = n → ∀ (f₁ : Fin a → Fin b) (f₂ : Fin b → Fin c)
      (h₁ : Monotone f₁) (h₂ : Monotone f₂),
      wordMap T X a b f₁ h₁ ≫ wordMap T X b c f₂ h₂ =
        wordMap T X a c (f₂ ∘ f₁) (h₂.comp h₁) from H _ a b c rfl f₁ f₂ h₁ h₂
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn f₁ f₂ h₁ h₂
  rcases c with _ | c
  · rcases b with _ | b
    · rcases a with _ | a
      · simp
      · exact (f₁ 0).elim0
    · exact (f₂ 0).elim0
  by_cases H₂ : ∀ j, f₂ j ≠ 0
  · rw [wordMap_of_forall_ne T X f₂ h₂ H₂, wordMap_of_forall_ne T X (f₂ ∘ f₁) (h₂.comp h₁) (fun i => H₂ (f₁ i)),
      ← Category.assoc, ih (a + b + c) (by omega) a b c rfl]
    rfl
  push Not at H₂
  obtain ⟨j, hj⟩ := H₂
  rcases b with _ | b
  · exact j.elim0
  have h20 : f₂ 0 = 0 := eq_zero_of_monotone h₂ hj
  rw [wordMap_of_eq_zero T X f₂ h₂ h20]
  by_cases H₁ : ∀ i, f₁ i ≠ 0
  · rw [wordMap_of_forall_ne T X f₁ h₁ H₁, Category.assoc, ← eta_naturality_assoc,
      eta_mu, Category.comp_id, ih (a + b + (c + 1)) (by omega) a b (c + 1) rfl]
    exact wordMap_congr T X (funext fun i => by simp [Fin.succ_pred]) _ _
  push Not at H₁
  obtain ⟨i, hi⟩ := H₁
  rcases a with _ | a
  · exact i.elim0
  have h10 : f₁ 0 = 0 := eq_zero_of_monotone h₁ hi
  have h0 : (f₂ ∘ f₁) 0 = 0 := by simp [h10, h20]
  have key := ih (a + (b + 1) + (c + 1)) (by omega) a (b + 1) (c + 1) rfl (f₁ ∘ Fin.succ) f₂
    (monotone_comp_succ h₁) h₂
  rw [wordMap_of_eq_zero T X f₂ h₂ h20] at key
  have key' : _ = wordMap T X a (c + 1) ((f₂ ∘ f₁) ∘ Fin.succ)
      (monotone_comp_succ (h₂.comp h₁)) := key
  rw [wordMap_of_eq_zero T X f₁ h₁ h10, wordMap_of_eq_zero T X (f₂ ∘ f₁) (h₂.comp h₁) h0, ← key']
  simp only [Functor.map_comp, Category.assoc, map_mu_mu, mu_naturality_assoc]

/-- Naturality of `wordMap` in the object. -/
theorem wordMap_natural {Y : C} (φ : X ⟶ Y) {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) :
    wordMap T X a b f hf ≫ pwMap T b φ = pwMap T a φ ≫ wordMap T Y a b f hf := by
  suffices H : ∀ n a b, a + b = n → ∀ (f : Fin a → Fin b) (hf : Monotone f),
      wordMap T X a b f hf ≫ pwMap T b φ = pwMap T a φ ≫ wordMap T Y a b f hf from
    H _ a b rfl f hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn f hf
  rcases b with _ | b
  · rcases a with _ | a
    · simp only [wordMap_zero_zero, Category.id_comp, Category.comp_id]
    · exact (f 0).elim0
  by_cases H : ∀ i, f i ≠ 0
  · rw [wordMap_of_forall_ne T X f hf H, wordMap_of_forall_ne T Y f hf H, Category.assoc]
    change _ ≫ _ ≫ T.map (pwMap T b φ) = _
    rw [← eta_naturality, ← Category.assoc, ih (a + b) (by omega) a b rfl, Category.assoc]
  push Not at H
  obtain ⟨i, hi⟩ := H
  rcases a with _ | a
  · exact i.elim0
  have h0 : f 0 = 0 := eq_zero_of_monotone hf hi
  rw [wordMap_of_eq_zero T X f hf h0, wordMap_of_eq_zero T Y f hf h0, Category.assoc]
  change _ ≫ _ ≫ T.map (pwMap T b φ) = T.map (pwMap T a φ) ≫ _
  rw [← mu_naturality, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  change T.map (_ ≫ pwMap T (b + 1) φ) ≫ _ = _
  rw [ih (a + (b + 1)) (by omega) a (b + 1) rfl]

/-! ### The cosimplicial object -/

/-- The cosimplicial resolution `C_T^n X = T^{n+1} X`, with `α : [m] ⟶ [n]` acting by
`wordMap`. -/
def resolution : CosimplicialObject C where
  obj x := pw T (x.len + 1) X
  map {x y} α := wordMap T X (x.len + 1) (y.len + 1) α.toOrderHom α.toOrderHom.monotone
  map_id x := by
    rw [← wordMap_id T X (x.len + 1)]
    exact wordMap_congr T X (by rw [SimplexCategory.id_toOrderHom]; rfl) _ _
  map_comp α β := by
    rw [wordMap_comp]
    exact wordMap_congr T X (by rw [SimplexCategory.comp_toOrderHom]; rfl) _ _

lemma resolution_obj (x : SimplexCategory) : (resolution T X).obj x = pw T (x.len + 1) X := rfl

lemma resolution_map {x y : SimplexCategory} (α : x ⟶ y) :
    (resolution T X).map α =
      wordMap T X (x.len + 1) (y.len + 1) α.toOrderHom α.toOrderHom.monotone := rfl

/-- The coaugmentation components `X ⟶ T^{n+1} X` (iterated units). -/
def coaug (x : SimplexCategory) : X ⟶ pw T (x.len + 1) X :=
  wordMap T X 0 (x.len + 1) Fin.elim0 (monotone_elim0 _)

/-- The resolution coaugmented by `X`. -/
def augmentedResolution : CosimplicialObject.Augmented C where
  left := X
  right := resolution T X
  hom :=
    { app := coaug T X
      naturality := fun x y α => by
        change 𝟙 X ≫ coaug T X y = coaug T X x ≫ (resolution T X).map α
        rw [Category.id_comp]
        exact (wordMap_congr T X (funext fun i => i.elim0) _ _).trans
          (wordMap_comp T X _ _ _ _).symm }

lemma augmentedResolution_left : (augmentedResolution T X).left = X := rfl

lemma augmentedResolution_right : (augmentedResolution T X).right = resolution T X := rfl

/-- The coaugmentation in degree `0` is the unit `η_X : X ⟶ T X`. -/
theorem augmentedResolution_hom_app_zero :
    (augmentedResolution T X).hom.app (SimplexCategory.mk 0) = T.η.app X := by
  change wordMap T X 0 1 _ _ = _
  rw [wordMap_of_forall_ne T X (Fin.elim0 : Fin 0 → Fin 1) (monotone_elim0 _) (fun i => i.elim0)]
  rw [wordMap_zero_zero, Category.id_comp]; rfl

/-! ### Coface and codegeneracy formulas -/

/-- `Fin.cases 0 (succ ∘ f)`: the monotone map obtained by adjoining an outermost position. -/
def liftFin {a b : ℕ} (f : Fin a → Fin b) : Fin (a + 1) → Fin (b + 1) :=
  Fin.cases 0 fun i => (f i).succ

lemma monotone_liftFin {a b : ℕ} {f : Fin a → Fin b} (hf : Monotone f) :
    Monotone (liftFin f) := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact Fin.zero_le _
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (by simp)
    | succ j => simpa [liftFin] using hf (Fin.succ_le_succ_iff.1 hij)

/-- Adjoining an outermost position applies `T`. -/
theorem wordMap_liftFin {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) :
    wordMap T X (a + 1) (b + 1) (liftFin f) (monotone_liftFin hf) = T.map (wordMap T X a b f hf) := by
  rw [wordMap_of_eq_zero T X _ _ rfl,
    wordMap_of_forall_ne T X _ _ (fun i => by simp [liftFin, Fin.succ_ne_zero])]
  rw [Functor.map_comp, Category.assoc, map_eta_mu, Category.comp_id]
  exact congrArg _ (wordMap_congr T X (funext fun i => by simp [liftFin]) _ _)

/-- `d^0 = η T^{n+1}` on `C^n`. -/
theorem resolution_δ_zero (n : ℕ) :
    (resolution T X).δ (0 : Fin (n + 2)) = T.η.app (pw T (n + 1) X) := by
  change wordMap T X (n + 1) (n + 2) _ _ = _
  rw [wordMap_of_forall_ne T X _ _ (fun i => by simp [SimplexCategory.δ, SimplexCategory.mkHom,
    Fin.succ_ne_zero])]
  have : wordMap T X (n + 1) (n + 1) _ (monotone_pred (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom.monotone
      (fun i => by simp [SimplexCategory.δ, SimplexCategory.mkHom, Fin.succ_ne_zero])) =
      𝟙 _ := by
    rw [← wordMap_id T X (n + 1)]
    exact wordMap_congr T X (funext fun i => by simp [SimplexCategory.δ, SimplexCategory.mkHom]) _ _
  rw [this, Category.id_comp]
  rfl

/-- `d^{i+1} = T d^i` (from `C^{n+1}`). -/
theorem resolution_δ_succ {n : ℕ} (i : Fin (n + 2)) :
    (resolution T X).δ i.succ = T.map ((resolution T X).δ i) := by
  change wordMap T X (n + 2) (n + 3) _ _ = T.map (wordMap T X (n + 1) (n + 2) _ _)
  rw [← wordMap_liftFin]
  exact wordMap_congr T X (funext fun j => by
    induction j using Fin.cases <;> simp [SimplexCategory.δ, SimplexCategory.mkHom, liftFin,
      Fin.succ_succAbove_succ]) _ _

/-- `d^1 = T η` on `C^0 = T X`. -/
theorem resolution_δ_one_zero :
    (resolution T X).δ (1 : Fin 2) = T.map (T.η.app X) := by
  change wordMap T X 1 2 _ _ = _
  rw [← augmentedResolution_hom_app_zero]
  change _ = T.map (wordMap T X 0 1 Fin.elim0 _)
  rw [← wordMap_liftFin]
  exact wordMap_congr T X (funext fun j => by
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact j.elim0) _ _

/-- `s^0 = μ T^n` (from `C^{n+1}`). -/
theorem resolution_σ_zero (n : ℕ) :
    (resolution T X).σ (0 : Fin (n + 1)) = T.μ.app (pw T n X) := by
  change wordMap T X (n + 2) (n + 1) _ _ = _
  rw [wordMap_of_eq_zero T X _ _ (by simp [SimplexCategory.σ, SimplexCategory.mkHom])]
  have : wordMap T X (n + 1) (n + 1) _ (monotone_comp_succ
      (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom.monotone) = 𝟙 _ := by
    rw [← wordMap_id T X (n + 1)]
    exact wordMap_congr T X (funext fun i => by simp [SimplexCategory.σ, SimplexCategory.mkHom]) _ _
  rw [this, T.map_id, Category.id_comp]
  rfl

/-- `s^{i+1} = T s^i` (from `C^{n+2}`). -/
theorem resolution_σ_succ {n : ℕ} (i : Fin (n + 1)) :
    (resolution T X).σ i.succ = T.map ((resolution T X).σ i) := by
  change wordMap T X (n + 3) (n + 2) _ _ = T.map (wordMap T X (n + 2) (n + 1) _ _)
  rw [← wordMap_liftFin]
  exact wordMap_congr T X (funext fun j => by
    induction j using Fin.cases <;> simp [SimplexCategory.σ, SimplexCategory.mkHom, liftFin,
      Fin.succ_predAbove_succ]) _ _

/-! ### Closed forms `d^i = T^i η T^{n+1-i}` and `s^i = T^i μ T^{n-i}` -/

/-! ### Functoriality in the object -/

/-- The map of resolutions induced by `φ : X ⟶ Y`, given by `T^{n+1} φ` in degree `n`. -/
def resolutionMap {X Y : C} (φ : X ⟶ Y) : resolution T X ⟶ resolution T Y where
  app x := pwMap T (x.len + 1) φ
  naturality _ _ _ := wordMap_natural T X φ _ _

lemma resolutionMap_app {Y : C} (φ : X ⟶ Y) (x : SimplexCategory) :
    (resolutionMap T φ).app x = pwMap T (x.len + 1) φ := rfl

/-- The resolution as a functor `C ⥤ CosimplicialObject C`. -/
def resolutionFunctor : C ⥤ CosimplicialObject C where
  obj := resolution T
  map := resolutionMap T
  map_id X := by ext x; exact pwMap_id T _ X
  map_comp φ ψ := by ext x; exact pwMap_comp T _ φ ψ

/-! ### The product map -/

section Product

variable [MonoidalCategory C] [T.toFunctor.LaxMonoidal]

/-- The product map `m_{X,Y} : T X ⊗ T Y ⟶ T (X ⊗ Y)` of the lax monoidal structure. -/
def pm (X Y : C) : T.obj X ⊗ T.obj Y ⟶ T.obj (X ⊗ Y) := Functor.LaxMonoidal.μ T.toFunctor X Y

@[reassoc]
lemma pm_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (T.map f ⊗ₘ T.map g) ≫ pm T X' Y' = pm T X Y ≫ T.map (f ⊗ₘ g) :=
  Functor.LaxMonoidal.μ_natural T.toFunctor f g

/-- `η` respects products: `(η_X ⊗ η_Y) ≫ m = η_{X ⊗ Y}`. -/
@[reassoc]
lemma eta_tensor [NatTrans.IsMonoidal T.η] (X Y : C) :
    (eta T X ⊗ₘ eta T Y) ≫ pm T X Y = eta T (X ⊗ Y) := by
  have := NatTrans.IsMonoidal.tensor (τ := T.η) X Y
  simp only [Functor.LaxMonoidal.id_μ, Category.id_comp] at this
  exact this.symm

/-- `μ` respects products: `(μ_X ⊗ μ_Y) ≫ m = m_{TX,TY} ≫ T m ≫ μ_{X ⊗ Y}`. -/
@[reassoc]
lemma mu_tensor [NatTrans.IsMonoidal T.μ] (X Y : C) :
    (mu T X ⊗ₘ mu T Y) ≫ pm T X Y = pm T (T.obj X) (T.obj Y) ≫ T.map (pm T X Y) ≫ mu T (X ⊗ Y) := by
  have := NatTrans.IsMonoidal.tensor (τ := T.μ) X Y
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at this
  exact this.symm

/-- The iterated product maps `m^{(0)} = 𝟙`, `m^{(r+1)} = m_{T^r X, T^r Y} ≫ T m^{(r)}`. -/
def iterProd (X Y : C) : (r : ℕ) → (pw T r X ⊗ pw T r Y ⟶ pw T r (X ⊗ Y))
  | 0 => 𝟙 _
  | r + 1 => pm T (pw T r X) (pw T r Y) ≫ T.map (iterProd X Y r)

lemma iterProd_zero (X Y : C) : iterProd T X Y 0 = 𝟙 (X ⊗ Y) := rfl

lemma iterProd_succ (X Y : C) (r : ℕ) :
    iterProd T X Y (r + 1) = pm T (pw T r X) (pw T r Y) ≫ T.map (iterProd T X Y r) := rfl

/-- Naturality of the iterated product maps. -/
theorem iterProd_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') (r : ℕ) :
    (pwMap T r f ⊗ₘ pwMap T r g) ≫ iterProd T X' Y' r = iterProd T X Y r ≫ pwMap T r (f ⊗ₘ g) := by
  induction r with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ r ih =>
    change (T.map (pwMap T r f) ⊗ₘ T.map (pwMap T r g)) ≫ pm T _ _ ≫ T.map (iterProd T X' Y' r) =
      (pm T _ _ ≫ T.map (iterProd T X Y r)) ≫ T.map (pwMap T r (f ⊗ₘ g))
    rw [pm_natural_assoc, ← Functor.map_comp, ih, Functor.map_comp, Category.assoc]

variable [NatTrans.IsMonoidal T.η] [NatTrans.IsMonoidal T.μ]

/-- The iterated product maps commute with the action of every monotone map. -/
theorem wordMap_tensor (X Y : C) {a b : ℕ} (f : Fin a → Fin b) (hf : Monotone f) :
    (wordMap T X a b f hf ⊗ₘ wordMap T Y a b f hf) ≫ iterProd T X Y b =
      iterProd T X Y a ≫ wordMap T (X ⊗ Y) a b f hf := by
  suffices H : ∀ n a b, a + b = n → ∀ (f : Fin a → Fin b) (hf : Monotone f),
      (wordMap T X a b f hf ⊗ₘ wordMap T Y a b f hf) ≫ iterProd T X Y b =
        iterProd T X Y a ≫ wordMap T (X ⊗ Y) a b f hf from H _ a b rfl f hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hn f hf
  rcases b with _ | b
  · rcases a with _ | a
    · simp only [wordMap_zero_zero, MonoidalCategory.id_tensorHom_id]
      rfl
    · exact (f 0).elim0
  by_cases H : ∀ i, f i ≠ 0
  · rw [wordMap_of_forall_ne T X f hf H, wordMap_of_forall_ne T Y f hf H,
      wordMap_of_forall_ne T (X ⊗ Y) f hf H, iterProd_succ,
      ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, eta_tensor_assoc,
      ← eta_naturality, ← Category.assoc, ih (a + b) (by omega) a b rfl, Category.assoc]
  push Not at H
  obtain ⟨i, hi⟩ := H
  rcases a with _ | a
  · exact i.elim0
  have h0 : f 0 = 0 := eq_zero_of_monotone hf hi
  have key := ih (a + (b + 1)) (by omega) a (b + 1) rfl (f ∘ Fin.succ) (monotone_comp_succ hf)
  rw [iterProd_succ] at key
  rw [wordMap_of_eq_zero T X f hf h0, wordMap_of_eq_zero T Y f hf h0,
    wordMap_of_eq_zero T (X ⊗ Y) f hf h0, iterProd_succ, iterProd_succ,
    ← MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc, mu_tensor_assoc,
    ← mu_naturality, pm_natural_assoc]
  simp only [← Functor.map_comp_assoc, Category.assoc]
  rw [key, Functor.map_comp_assoc]

/-- The map of cosimplicial objects `C_T^• X ⊗ C_T^• Y ⟶ C_T^• (X ⊗ Y)`, given in degree `n`
by `m^{(n+1)}` (objectwise product of cosimplicial objects). -/
def productMap (X Y : C) : resolution T X ⊗ resolution T Y ⟶ resolution T (X ⊗ Y) where
  app x := iterProd T X Y (x.len + 1)
  naturality _ _ α := wordMap_tensor T X Y _ α.toOrderHom.monotone

lemma productMap_app (X Y : C) (x : SimplexCategory) :
    (productMap T X Y).app x = iterProd T X Y (x.len + 1) := rfl

/-- Naturality of the product map in both objects. -/
theorem productMap_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (resolutionMap T f ⊗ₘ resolutionMap T g) ≫ productMap T X' Y' =
      productMap T X Y ≫ resolutionMap T (f ⊗ₘ g) := by
  ext x
  exact iterProd_natural T f g _

/-- The objectwise product of two coaugmented cosimplicial objects. -/
def augTensor (A B : CosimplicialObject.Augmented C) : CosimplicialObject.Augmented C where
  left := A.left ⊗ B.left
  right := A.right ⊗ B.right
  hom :=
    { app x := A.hom.app x ⊗ₘ B.hom.app x
      naturality x y α := by
        have hA := A.hom.naturality α
        have hB := B.hom.naturality α
        simp only [Functor.const_obj_map, Functor.id_obj] at hA hB
        change 𝟙 (A.left ⊗ B.left) ≫ (A.hom.app y ⊗ₘ B.hom.app y) =
          (A.hom.app x ⊗ₘ B.hom.app x) ≫ (A.right.map α ⊗ₘ B.right.map α)
        rw [Category.id_comp, MonoidalCategory.tensorHom_comp_tensorHom, ← hA, ← hB]
        simp }

end Product

/-! ### Summary in a category with chosen finite products -/

end StableAdams.ArithmeticFractureSquare.MonadResolution
