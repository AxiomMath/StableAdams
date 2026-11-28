module

public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.Order.Fin.Basic
import Batteries.Data.Fin.Lemmas
import Mathlib.Data.Finset.Attr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The two-sided monadic bar construction `B(F, D, X)`

For a monad `D` on a
category `C`, a right `D`-module `F : C ⥤ A` (an action `ρ : F D ⟶ F`, unital and associative) and
a `D`-algebra `X`, the simplicial object `B(F, D, X)` has `q`-simplices `F D^q X`; its outer faces
use the right action on `F` and the algebra action on `X`, its interior faces use `μ`, its
degeneracies use `η`.

The simplicial structure is constructed for *every* monotone map at once:

* `pw D q = D^q` (the outermost letter applied last), `up p : c ⟶ D^p c` the iterated unit;
* `M X q p h : D^q X ⟶ D^p X` multiplies the letters of `D^q X` into the letters of `D^p X`
  prescribed by a monotone `h : Fin q → Fin (p + 1)` (value `p` = absorbed into `X` by the
  algebra action), inserting units into the letters receiving nothing;
* `Act F ρ X q p g : F D^q X ⟶ F D^p X` for monotone `g : Fin q → Fin (p + 2)` (value `0` =
  absorbed into `F` by `ρ`, value `p + 1` = absorbed into `X`);
* `jy θ` (Joyal duality): letter `i` of `F D^q X` (the gap between vertices `i` and `i + 1` of
  `[q]`) goes to slot `#{k | θ k ≤ i}` of `F D^p X`.

Generalized associativity (`M_comp`, `Act_comp`) and `jy_comp` give the functor `bar`.
-/

open CategoryTheory Opposite

universe v₁ u₁ v₂ u₂

namespace StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar

variable {C : Type u₁} [Category.{v₁} C] (D : Monad C)

/-- The unit, with its plain type. -/
def eta (c : C) : c ⟶ D.obj c := D.η.app c
/-- The multiplication, with its plain type. -/
def mu (c : C) : D.obj (D.obj c) ⟶ D.obj c := D.μ.app c

@[reassoc]
lemma eta_nat {c c' : C} (f : c ⟶ c') : eta D c ≫ D.map f = f ≫ eta D c' :=
  (D.η.naturality f).symm

@[reassoc]
lemma mu_nat {c c' : C} (f : c ⟶ c') :
    mu D c ≫ D.map f = D.map (D.map f) ≫ mu D c' :=
  (D.μ.naturality f).symm

@[reassoc (attr := simp)]
lemma eta_mu (c : C) : eta D (D.obj c) ≫ mu D c = 𝟙 (D.obj c) := D.left_unit c

@[reassoc (attr := simp)]
lemma map_eta_mu (c : C) : D.map (eta D c) ≫ mu D c = 𝟙 (D.obj c) := D.right_unit c

@[reassoc]
lemma map_mu_mu (c : C) : D.map (mu D c) ≫ mu D c = mu D (D.obj c) ≫ mu D c := D.assoc c

@[reassoc (attr := simp)]
lemma eta_alg (X : D.Algebra) : eta D X.A ≫ X.a = 𝟙 X.A := X.unit

@[reassoc]
lemma mu_alg (X : D.Algebra) : mu D X.A ≫ X.a = D.map X.a ≫ X.a := X.assoc

/-- `D^q c`; `D^{q+1} c = D (D^q c)`. -/
@[reducible] def pw : ℕ → C → C
  | 0, c => c
  | n + 1, c => D.obj (pw n c)

/-- `D^q` on morphisms. -/
def pwm : (n : ℕ) → {c c' : C} → (c ⟶ c') → (pw D n c ⟶ pw D n c')
  | 0, _, _, f => f
  | n + 1, _, _, f => D.map (pwm n f)

lemma pwm_zero {c c' : C} (f : c ⟶ c') : pwm D 0 f = f := rfl
lemma pwm_succ (n : ℕ) {c c' : C} (f : c ⟶ c') : pwm D (n + 1) f = D.map (pwm D n f) := rfl

lemma pwm_id (n : ℕ) (c : C) : pwm D n (𝟙 c) = 𝟙 _ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pwm_succ, ih]; exact D.map_id _

lemma pwm_comp (n : ℕ) {c c' c'' : C} (f : c ⟶ c') (g : c' ⟶ c'') :
    pwm D n (f ≫ g) = pwm D n f ≫ pwm D n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pwm_succ, ih]; exact D.map_comp _ _

/-- The iterated unit `c ⟶ D^p c`. -/
def up : (p : ℕ) → (c : C) → (c ⟶ pw D p c)
  | 0, c => 𝟙 c
  | p + 1, c => up p c ≫ eta D (pw D p c)

lemma up_zero (c : C) : up D 0 c = 𝟙 c := rfl
lemma up_succ (p : ℕ) (c : C) : up D (p + 1) c = up D p c ≫ eta D (pw D p c) := rfl

@[reassoc]
lemma up_nat (p : ℕ) {c c' : C} (f : c ⟶ c') : f ≫ up D p c' = up D p c ≫ pwm D p f := by
  induction p with
  | zero => simp [up_zero, pwm_zero]
  | succ p ih =>
    rw [up_succ, up_succ, ← Category.assoc, ih, Category.assoc, Category.assoc, pwm_succ,
      eta_nat]

/-- Lower every slot by one. -/
def dec {q p : ℕ} (h : Fin q → Fin (p + 2)) : Fin q → Fin (p + 1) :=
  fun i => ⟨(h i).val - 1, by have := (h i).isLt; omega⟩

@[simp] lemma dec_val {q p : ℕ} (h : Fin q → Fin (p + 2)) (i : Fin q) :
    (dec h i).val = (h i).val - 1 := rfl

variable {D}

/-- One step of the recursion defining `M`, by recursion on the target length. -/
def Mstep (X : D.Algebra) (q : ℕ)
    (prev : ∀ p : ℕ, (Fin q → Fin (p + 1)) → (pw D q X.A ⟶ pw D p X.A)) :
    ∀ p : ℕ, (Fin (q + 1) → Fin (p + 1)) → (pw D (q + 1) X.A ⟶ pw D p X.A)
  | 0, h => D.map (prev 0 (fun i => h i.succ)) ≫ X.a
  | p + 1, h =>
    if h 0 = 0 then D.map (prev (p + 1) (fun i => h i.succ)) ≫ mu D (pw D p X.A)
    else Mstep X q prev p (dec h) ≫ eta D (pw D p X.A)

/-- **Block multiplication** `D^q X ⟶ D^p X` along `h : Fin q → Fin (p + 1)`. -/
def M (X : D.Algebra) : (q p : ℕ) → (Fin q → Fin (p + 1)) → (pw D q X.A ⟶ pw D p X.A)
  | 0, p, _ => up D p X.A
  | q + 1, p, h => Mstep X q (M X q) p h

variable (X : D.Algebra)

lemma M_zero (p : ℕ) (h : Fin 0 → Fin (p + 1)) : M X 0 p h = up D p X.A := rfl

lemma M_succ_zero (q : ℕ) (h : Fin (q + 1) → Fin 1) :
    M X (q + 1) 0 h = D.map (M X q 0 (fun i => h i.succ)) ≫ X.a := rfl

lemma M_succ_succ_of_eq (q p : ℕ) (h : Fin (q + 1) → Fin (p + 2)) (h0 : h 0 = 0) :
    M X (q + 1) (p + 1) h =
      D.map (M X q (p + 1) (fun i => h i.succ)) ≫ mu D (pw D p X.A) := by
  change Mstep X q (M X q) (p + 1) h = _
  rw [Mstep, ite_eq_left h0]

lemma M_succ_succ_of_ne (q p : ℕ) (h : Fin (q + 1) → Fin (p + 2)) (h0 : h 0 ≠ 0) :
    M X (q + 1) (p + 1) h = M X (q + 1) p (dec h) ≫ eta D (pw D p X.A) := by
  change Mstep X q (M X q) (p + 1) h = Mstep X q (M X q) p (dec h) ≫ _
  rw [Mstep, ite_eq_right h0]

/-- If no letter goes to the outermost target letter, it is a unit. -/
lemma M_eta_of_ne (q p : ℕ) (h : Fin q → Fin (p + 2)) (hne : ∀ i, h i ≠ 0) :
    M X q (p + 1) h = M X q p (dec h) ≫ eta D (pw D p X.A) := by
  cases q with
  | zero => rfl
  | succ q => exact M_succ_succ_of_ne X q p h (hne 0)

lemma M_congr {q p : ℕ} {h h' : Fin q → Fin (p + 1)} (e : h = h') : M X q p h = M X q p h' := by
  rw [e]

/-- Inserting units and then multiplying gives units. -/
theorem up_M : ∀ (p r : ℕ) (k : Fin p → Fin (r + 1)), up D p X.A ≫ M X p r k = up D r X.A
  | 0, r, k => by rw [up_zero, Category.id_comp]; rfl
  | p + 1, 0, k => by
    rw [M_succ_zero, up_succ, Category.assoc, eta_nat_assoc, eta_alg, Category.comp_id]
    exact up_M p 0 _
  | p + 1, r + 1, k => by
    by_cases h0 : k 0 = 0
    · rw [M_succ_succ_of_eq X p r k h0, up_succ, Category.assoc, eta_nat_assoc, eta_mu,
        Category.comp_id, up_M p (r + 1)]
    · rw [M_succ_succ_of_ne X p r k h0, ← Category.assoc, up_M (p + 1) r, up_succ]

/-- The unit absorbed by the next letter. -/
theorem eta_M : ∀ (p r : ℕ) (k : Fin (p + 1) → Fin (r + 1)), Monotone k →
    eta D (pw D p X.A) ≫ M X (p + 1) r k = M X p r (fun i => k i.succ)
  | p, 0, k, _ => by
    rw [M_succ_zero, eta_nat_assoc, eta_alg, Category.comp_id]
  | p, r + 1, k, hk => by
    by_cases h0 : k 0 = 0
    · rw [M_succ_succ_of_eq X p r k h0, eta_nat_assoc, eta_mu, Category.comp_id]
    · rw [M_succ_succ_of_ne X p r k h0, ← Category.assoc,
        eta_M p r (dec k) (fun a b hab => by
          have := hk hab; simp only [Fin.le_def, dec_val] at this ⊢; omega)]
      have hne : ∀ i : Fin p, k i.succ ≠ 0 := fun i h => by
        have := hk (Fin.zero_le i.succ)
        rw [h] at this
        exact h0 (Fin.le_zero_iff.1 this)
      rw [M_eta_of_ne X p r (fun i => k i.succ) hne]
      rfl

/-! ### Generalized associativity -/

/-- Extend `k` by sending the last slot (`X`) to the last slot. -/
def ext {p r : ℕ} (k : Fin p → Fin (r + 1)) : Fin (p + 1) → Fin (r + 1) :=
  fun s => if hs : s.val < p then k ⟨s.val, hs⟩ else Fin.last r

lemma mono_succ {q p : ℕ} {h : Fin (q + 1) → Fin p} (hh : Monotone h) :
    Monotone (fun i : Fin q => h i.succ) :=
  fun _ _ hab => hh (Fin.succ_le_succ_iff.2 hab)

lemma mono_dec {q p : ℕ} {h : Fin q → Fin (p + 2)} (hh : Monotone h) : Monotone (dec h) :=
  fun a b hab => by
    have := hh hab; simp only [Fin.le_def, dec_val] at this ⊢; omega

lemma ne_zero_of_mono {q p : ℕ} {h : Fin (q + 1) → Fin (p + 1)} (hh : Monotone h) (h0 : h 0 ≠ 0)
    (i : Fin (q + 1)) : h i ≠ 0 := fun e => by
  have := hh (Fin.zero_le i)
  rw [e] at this
  exact h0 (Fin.le_zero_iff.1 this)

lemma ext_succ_dec {p r : ℕ} (k : Fin (p + 1) → Fin (r + 1)) (s : Fin (p + 2)) (hs : s ≠ 0) :
    ext (fun i => k i.succ) (⟨s.val - 1, by omega⟩ : Fin (p + 1)) = ext k s := by
  have : 1 ≤ s.val := Nat.one_le_iff_ne_zero.2 fun e => hs (Fin.ext e)
  simp only [ext]
  by_cases h1 : s.val < p + 1
  · rw [dite_eq_left (show s.val - 1 < p by omega), dite_eq_left h1]
    congr 1; ext; simp only [Fin.val_succ]; omega
  · rw [dite_eq_right (show ¬ s.val - 1 < p by omega), dite_eq_right h1]

lemma ext_dec {p r : ℕ} (k : Fin p → Fin (r + 2)) (s : Fin (p + 1)) :
    ext (dec k) s = ⟨(ext k s).val - 1, by have := (ext k s).isLt; omega⟩ := by
  simp only [ext]
  split_ifs with h1
  · rfl
  · ext; simp

lemma M_subsingleton {q : ℕ} (h h' : Fin q → Fin 1) : M X q 0 h = M X q 0 h' :=
  M_congr X (funext fun _ => Subsingleton.elim _ _)

/-- Everything absorbed into `X`, then units. -/
theorem M_last : ∀ (q r : ℕ) (h : Fin (q + 1) → Fin (r + 1)), (∀ i, h i = Fin.last r) →
    M X (q + 1) r h = D.map (M X q 0 (fun _ => 0)) ≫ X.a ≫ up D r X.A
  | q, 0, h, _ => by
    rw [M_succ_zero, up_zero, Category.comp_id, M_subsingleton X _ (fun _ => 0)]
  | q, r + 1, h, hh => by
    rw [M_succ_succ_of_ne X q r h (by rw [hh]; exact fun e => by simp [Fin.ext_iff] at e),
      M_last q r (dec h) (fun i => by ext; simp [hh]), up_succ]
    simp only [Category.assoc]

/-- **Generalized associativity** for the block multiplications. -/
theorem M_comp : ∀ (q p r : ℕ) (h : Fin q → Fin (p + 1)) (k : Fin p → Fin (r + 1)),
    Monotone h → Monotone k → M X q p h ≫ M X p r k = M X q r (fun i => ext k (h i))
  | 0, p, r, h, k, _, _ => up_M X p r k
  | q + 1, 0, r, h, k, _, _ => by
    rw [M_succ_zero, M_zero, M_last X q r _ (fun i => by simp [ext]),
      M_subsingleton X _ (fun _ => 0), Category.assoc]
  | q + 1, p + 1, 0, h, k, hh, hk => by
    by_cases h0 : h 0 = 0
    · rw [M_succ_succ_of_eq X q p h h0, M_succ_zero, M_succ_zero, Category.assoc, mu_nat_assoc,
        mu_alg, ← D.map_comp_assoc, ← D.map_comp_assoc, Category.assoc, ← M_succ_zero,
        M_comp q (p + 1) 0 _ k (mono_succ hh) hk]
    · rw [M_succ_succ_of_ne X q p h h0, Category.assoc, eta_M X p 0 k hk,
        M_comp (q + 1) p 0 (dec h) _ (mono_dec hh) (mono_succ hk)]
      exact M_congr X (funext fun i => ext_succ_dec k (h i) (ne_zero_of_mono hh h0 i))
  | q + 1, p + 1, r + 1, h, k, hh, hk => by
    by_cases h0 : h 0 = 0
    · by_cases k0 : k 0 = 0
      · have e0 : ext k (h 0) = 0 := by rw [h0]; simpa [ext] using k0
        rw [M_succ_succ_of_eq X q p h h0, M_succ_succ_of_eq X p r k k0,
          M_succ_succ_of_eq X q r _ e0, Category.assoc, mu_nat_assoc, ← map_mu_mu,
          ← D.map_comp_assoc, ← D.map_comp_assoc, Category.assoc,
          ← M_succ_succ_of_eq X p r k k0, M_comp q (p + 1) (r + 1) _ k (mono_succ hh) hk]
      · have e0 : ext k (h 0) ≠ 0 := by rw [h0]; simpa [ext] using k0
        rw [M_succ_succ_of_ne X p r k k0, M_succ_succ_of_ne X q r _ e0, ← Category.assoc,
          M_comp (q + 1) (p + 1) r h (dec k) hh (mono_dec hk)]
        exact congrArg (· ≫ _) (M_congr X (funext fun i => ext_dec k (h i)))
    · rw [M_succ_succ_of_ne X q p h h0, Category.assoc, eta_M X p (r + 1) k hk,
        M_comp (q + 1) p (r + 1) (dec h) _ (mono_dec hh) (mono_succ hk)]
      exact M_congr X (funext fun i => ext_succ_dec k (h i) (ne_zero_of_mono hh h0 i))
termination_by q p r => q + p + r

theorem M_id : ∀ q : ℕ, M X q q Fin.castSucc = 𝟙 _
  | 0 => rfl
  | q + 1 => by
    rw [M_succ_succ_of_eq X q q _ rfl,
      M_eta_of_ne X q q _ (fun i e => by simp [Fin.ext_iff] at e)]
    have : dec (fun i : Fin q => (i.succ.castSucc : Fin (q + 2))) = Fin.castSucc :=
      funext fun i => by ext; simp
    rw [this, M_id q, Category.id_comp]
    exact map_eta_mu D _

/-! ### Right modules and the two-sided action -/

variable (D) in
/-- A right `D`-module `F : C ⥤ A`: a natural, unital, associative action `F D ⟶ F`. -/
structure RMod (A : Type u₂) [Category.{v₂} A] where
  /-- The functor. -/
  F : C ⥤ A
  /-- The action. -/
  ρ : ∀ c : C, F.obj (D.obj c) ⟶ F.obj c
  nat : ∀ {c c' : C} (f : c ⟶ c'), F.map (D.map f) ≫ ρ c' = ρ c ≫ F.map f
  unit : ∀ c : C, F.map (eta D c) ≫ ρ c = 𝟙 _
  assoc : ∀ c : C, F.map (mu D c) ≫ ρ c = ρ (D.obj c) ≫ ρ c

variable {A : Type u₂} [Category.{v₂} A] (Mo : RMod D A)

/-- **The two-sided action** `F D^q X ⟶ F D^p X` along `g : Fin q → Fin (p + 2)`. -/
def Act : (q p : ℕ) → (Fin q → Fin (p + 2)) → (Mo.F.obj (pw D q X.A) ⟶ Mo.F.obj (pw D p X.A))
  | 0, p, _ => Mo.F.map (up D p X.A)
  | q + 1, p, g =>
    if g 0 = 0 then Mo.ρ (pw D q X.A) ≫ Act q p (fun i => g i.succ)
    else Mo.F.map (M X (q + 1) p (dec g))

lemma Act_zero (p : ℕ) (g : Fin 0 → Fin (p + 2)) : Act X Mo 0 p g = Mo.F.map (up D p X.A) := rfl

lemma Act_succ_of_eq (q p : ℕ) (g : Fin (q + 1) → Fin (p + 2)) (h0 : g 0 = 0) :
    Act X Mo (q + 1) p g = Mo.ρ (pw D q X.A) ≫ Act X Mo q p (fun i => g i.succ) := by
  change (if g 0 = 0 then _ else _) = _
  rw [ite_eq_left h0]

lemma Act_of_ne (q p : ℕ) (g : Fin q → Fin (p + 2)) (hne : ∀ i, g i ≠ 0) :
    Act X Mo q p g = Mo.F.map (M X q p (dec g)) := by
  cases q with
  | zero => rfl
  | succ q =>
    change (if g 0 = 0 then _ else _) = _
    rw [ite_eq_right (hne 0)]

lemma Act_congr {q p : ℕ} {g g' : Fin q → Fin (p + 2)} (e : g = g') :
    Act X Mo q p g = Act X Mo q p g' := by rw [e]

/-- Absorbing the outermost letter into `F`. -/
theorem M_rho : ∀ (q p : ℕ) (h : Fin q → Fin (p + 2)), Monotone h →
    Mo.F.map (M X q (p + 1) h) ≫ Mo.ρ (pw D p X.A) = Act X Mo q p h
  | 0, p, h, _ => by
    rw [M_zero, up_succ, Mo.F.map_comp, Category.assoc, Mo.unit, Category.comp_id]; rfl
  | q + 1, p, h, hh => by
    by_cases h0 : h 0 = 0
    · rw [M_succ_succ_of_eq X q p h h0, Act_succ_of_eq X Mo q p h h0, Mo.F.map_comp,
        Category.assoc, Mo.assoc, ← Category.assoc, Mo.nat, Category.assoc,
        M_rho q p _ (mono_succ hh)]
    · rw [M_succ_succ_of_ne X q p h h0, Act_of_ne X Mo _ p h (ne_zero_of_mono hh h0),
        Mo.F.map_comp, Category.assoc, Mo.unit, Category.comp_id]

/-- Extend `k` by `0 ↦ 0` (the `F` slot) and `last ↦ last` (the `X` slot). -/
def ext2 {p r : ℕ} (k : Fin p → Fin (r + 2)) : Fin (p + 2) → Fin (r + 2) :=
  fun s => if s.val = 0 then 0 else if hs : s.val - 1 < p then k ⟨s.val - 1, hs⟩ else Fin.last _

lemma ext2_succ_of_eq {p r : ℕ} (k : Fin (p + 1) → Fin (r + 2)) (k0 : k 0 = 0) (s : Fin (p + 2)) :
    ext2 (fun i => k i.succ) s = ext2 k s.succ := by
  simp only [ext2, Fin.val_succ]
  by_cases hs : s.val = 0
  · rw [ite_eq_left hs, ite_eq_right (by omega), dite_eq_left (by omega)]
    rw [← k0]; congr 1; ext; simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (by omega)]
    by_cases h1 : s.val - 1 < p
    · rw [dite_eq_left h1, dite_eq_left (by omega)]; congr 1; ext; simp only [Fin.val_succ]; omega
    · rw [dite_eq_right h1, dite_eq_right (by omega)]

lemma dec_ext2_succ {p r : ℕ} (k : Fin (p + 1) → Fin (r + 2)) (s : Fin (p + 2)) :
    (⟨(ext2 k s.succ).val - 1, by have := (ext2 k s.succ).isLt; omega⟩ : Fin (r + 1)) =
      ext (dec k) s := by
  apply Fin.ext
  change (ext2 k s.succ).val - 1 = (ext (dec k) s).val
  unfold ext2 ext
  rw [ite_eq_right (by simp)]
  by_cases h2 : s.val < p + 1
  · rw [dite_eq_left (show s.succ.val - 1 < p + 1 by simp; omega), dite_eq_left h2]
    simp only [dec_val, Fin.val_succ, add_tsub_cancel_right]
  · rw [dite_eq_right (show ¬ s.succ.val - 1 < p + 1 by simp; omega), dite_eq_right h2]
    simp

lemma ext2_succ_ne {p r : ℕ} {k : Fin (p + 1) → Fin (r + 2)} (hk : Monotone k) (k0 : k 0 ≠ 0)
    (s : Fin (p + 2)) : ext2 k s.succ ≠ 0 := by
  simp only [ext2, Fin.val_succ]
  rw [ite_eq_right (by omega)]
  split_ifs with h1
  · exact ne_zero_of_mono hk k0 _
  · exact fun e => by simp [Fin.ext_iff] at e

lemma ext2_dec_succ {p r : ℕ} (k : Fin p → Fin (r + 2)) (s : Fin (p + 2)) (hs : s ≠ 0) :
    ext2 k (⟨s.val - 1, by omega⟩ : Fin (p + 1)).succ = ext2 k s := by
  have : (⟨s.val - 1, by omega⟩ : Fin (p + 1)).succ = s := by
    ext; simp only [Fin.val_succ]; have := Nat.one_le_iff_ne_zero.2 fun e => hs (Fin.ext e); omega
  rw [this]

lemma mono_fin0 {α : Type*} [Preorder α] (f : Fin 0 → α) : Monotone f := fun a => a.elim0

/-- The two halves of the composition law for `Act`, by induction on the middle length. -/
def AFprop (p : ℕ) : Prop :=
  ∀ (q r : ℕ) (h : Fin q → Fin (p + 1)) (k : Fin p → Fin (r + 2)), Monotone h → Monotone k →
    Mo.F.map (M X q p h) ≫ Act X Mo p r k = Act X Mo q r (fun i => ext2 k (h i).succ)

/-- The composition law for `Act` at middle length `p`. -/
def Compprop (p : ℕ) : Prop :=
  ∀ (q r : ℕ) (g : Fin q → Fin (p + 2)) (k : Fin p → Fin (r + 2)), Monotone g → Monotone k →
    Act X Mo q p g ≫ Act X Mo p r k = Act X Mo q r (fun i => ext2 k (g i))

lemma comp_of_AF (p : ℕ) (hAF : AFprop X Mo p) : Compprop X Mo p := by
  intro q
  induction q with
  | zero => intro r g k _ hk; exact hAF 0 r Fin.elim0 k (mono_fin0 _) hk
  | succ q ih =>
    intro r g k hg hk
    by_cases h0 : g 0 = 0
    · have e0 : ext2 k (g 0) = 0 := by rw [h0]; simp [ext2]
      rw [Act_succ_of_eq X Mo q p g h0, Category.assoc, ih r _ k (mono_succ hg) hk,
        Act_succ_of_eq X Mo q r _ e0]
    · rw [Act_of_ne X Mo _ p g (ne_zero_of_mono hg h0), hAF _ r _ k (mono_dec hg) hk]
      exact Act_congr X Mo (funext fun i => ext2_dec_succ k (g i) (ne_zero_of_mono hg h0 i))

lemma AF_zero : AFprop X Mo 0 := by
  intro q r h k hh hk
  rw [Act_zero, ← Mo.F.map_comp]
  have hne : ∀ i, ext2 k (h i).succ ≠ 0 := fun i => by
    simp only [ext2, Fin.val_succ]; rw [ite_eq_right (by omega), dite_eq_right (by omega)]
    exact fun e => by simp [Fin.ext_iff] at e
  rw [Act_of_ne X Mo q r _ hne]
  congr 1
  have := M_comp X q 0 r h (fun _ => 0) hh (mono_fin0 _)
  rw [M_zero] at this
  rw [this]
  refine M_congr X (funext fun i => ?_)
  ext
  simp [ext, ext2]

lemma AF_succ (p : ℕ) (hC : Compprop X Mo p) : AFprop X Mo (p + 1) := by
  intro q r h k hh hk
  by_cases k0 : k 0 = 0
  · rw [Act_succ_of_eq X Mo p r k k0, ← Category.assoc, M_rho X Mo q p h hh,
      hC q r h _ hh (mono_succ hk)]
    exact Act_congr X Mo (funext fun i => ext2_succ_of_eq k k0 (h i))
  · rw [Act_of_ne X Mo _ r k (fun i => ne_zero_of_mono hk k0 i), ← Mo.F.map_comp,
      M_comp X q (p + 1) r h (dec k) hh (mono_dec hk),
      Act_of_ne X Mo q r _ (fun i => ext2_succ_ne hk k0 (h i))]
    congr 2
    exact funext fun i => (dec_ext2_succ k (h i)).symm

theorem AF_comp (p : ℕ) : AFprop X Mo p ∧ Compprop X Mo p := by
  induction p with
  | zero => exact ⟨AF_zero X Mo, comp_of_AF X Mo 0 (AF_zero X Mo)⟩
  | succ p ih =>
    have h := AF_succ X Mo p ih.2
    exact ⟨h, comp_of_AF X Mo _ h⟩

/-- **Generalized associativity for the two-sided action.** -/
theorem Act_comp (q p r : ℕ) (g : Fin q → Fin (p + 2)) (k : Fin p → Fin (r + 2))
    (hg : Monotone g) (hk : Monotone k) :
    Act X Mo q p g ≫ Act X Mo p r k = Act X Mo q r (fun i => ext2 k (g i)) :=
  (AF_comp X Mo p).2 q r g k hg hk

theorem Act_id (q : ℕ) : Act X Mo q q (fun i => i.castSucc.succ) = 𝟙 _ := by
  rw [Act_of_ne X Mo q q _ (fun i => Fin.succ_ne_zero _)]
  have : dec (fun i : Fin q => (i.castSucc.succ : Fin (q + 2))) = Fin.castSucc :=
    funext fun i => by ext; simp
  rw [this, M_id, Mo.F.map_id]

end StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.MBar
