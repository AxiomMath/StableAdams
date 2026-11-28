module

public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.CategoryTheory.Products.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The skeleton of finite pointed sets

The category `FinPt` whose objects are the pointed sets `𝐧 = {0, 1, …, n}` (based at `0`)
and whose morphisms are based maps. This is the skeleton of Segal's category `Γᵒᵖ` on which
Γ-spaces are defined. We also construct the smash product of
finite pointed sets, `𝐦 ∧ 𝐧 = 𝐦𝐧`, via the lexicographic enumeration of nonzero pairs.
-/

open CategoryTheory

namespace StableAdams.GammaSpaceHomotopyTheory

/-- The finite pointed set `{0, 1, …, n}` based at `0`, as an object of the skeleton of `Γᵒᵖ`. -/
@[ext]
structure FinPt : Type where
  /-- `𝐧` has `n` nonbase elements. -/
  n : ℕ

namespace FinPt

/-- The underlying type `Fin (n + 1)` of `𝐧`. -/
abbrev Elt (X : FinPt) : Type := Fin (X.n + 1)

/-- Based maps `𝐦 → 𝐧`. -/
@[ext]
structure Hom (X Y : FinPt) : Type where
  /-- the underlying map -/
  toFun : X.Elt → Y.Elt
  map_zero : toFun 0 = 0

attribute [simp] Hom.map_zero

instance : Category FinPt where
  Hom := Hom
  id X := ⟨id, rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, by simp⟩

@[simp] lemma id_toFun (X : FinPt) : (𝟙 X : Hom X X).toFun = id := rfl

@[simp] lemma comp_toFun {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : Hom X Z).toFun = g.toFun ∘ f.toFun := rfl

@[ext] lemma hom_ext {X Y : FinPt} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

/-- Shorthand for `𝐧`. -/
abbrev of (n : ℕ) : FinPt := ⟨n⟩

/-- The based map from `𝐧` to `𝟎`. -/
def toZero (X : FinPt) : X ⟶ of 0 := ⟨fun _ => 0, rfl⟩

/-- The based map from `𝟎` to `𝐧`. -/
def fromZero (X : FinPt) : of 0 ⟶ X := ⟨fun _ => 0, rfl⟩

instance : Subsingleton (of 0).Elt := inferInstanceAs (Subsingleton (Fin 1))

lemma hom_zero_ext {X : FinPt} (f g : of 0 ⟶ X) : f = g := by
  refine hom_ext fun x => ?_
  rw [show x = 0 from Fin.ext (by have := x.isLt; simp only [of, Elt] at this ⊢; omega),
    f.map_zero, g.map_zero]

/-- The zero map `𝐦 → 𝐧`, sending everything to the basepoint. -/
def zeroHom (X Y : FinPt) : X ⟶ Y := ⟨fun _ => 0, rfl⟩

lemma zeroHom_eq (X Y : FinPt) : zeroHom X Y = toZero X ≫ fromZero Y := rfl

/-- The `i`-th projection `𝐧 → 𝟏` of the Segal condition: `i ↦ 1`, `j ↦ 0` for `j ≠ i`. -/
def proj (n : ℕ) (i : Fin n) : of n ⟶ of 1 :=
  ⟨fun j => if j = i.succ then 1 else 0, by simp [Fin.succ_ne_zero i |>.symm]⟩

/-- The fold map `𝐧 → 𝟏` sending every nonbase element to `1`. -/
def fold (n : ℕ) : of n ⟶ of 1 :=
  ⟨fun j => if j = 0 then 0 else 1, by simp⟩

/-! ### Smash product of finite pointed sets -/

/-- The smash pair `i ∧ j ∈ 𝐦𝐧` of `i ∈ 𝐦` and `j ∈ 𝐧`. -/
def smashPair {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) : Fin (m * n + 1) :=
  if hi : i = 0 then 0 else if hj : j = 0 then 0 else
    (finProdFinEquiv (i.pred hi, j.pred hj)).succ

@[simp] lemma smashPair_zero_left {m n : ℕ} (j : Fin (n + 1)) :
    smashPair (0 : Fin (m + 1)) j = 0 := by simp [smashPair]

@[simp] lemma smashPair_zero_right {m n : ℕ} (i : Fin (m + 1)) :
    smashPair i (0 : Fin (n + 1)) = 0 := by simp [smashPair]

lemma smashPair_succ_succ {m n : ℕ} (a : Fin m) (b : Fin n) :
    smashPair a.succ b.succ = (finProdFinEquiv (a, b)).succ := by
  simp [smashPair, Fin.succ_ne_zero]

lemma smashPair_eq_zero_iff {m n : ℕ} (i : Fin (m + 1)) (j : Fin (n + 1)) :
    smashPair i j = 0 ↔ i = 0 ∨ j = 0 := by
  unfold smashPair
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, Fin.succ_ne_zero]

lemma smashPair_inj {m n : ℕ} {a a' : Fin m} {b b' : Fin n}
    (h : smashPair a.succ b.succ = smashPair a'.succ b'.succ) : a = a' ∧ b = b' := by
  rw [smashPair_succ_succ, smashPair_succ_succ, Fin.succ_inj] at h
  simpa using finProdFinEquiv.injective h

/-- Decomposition of an element of `𝐦𝐧`: it is `0` or a smash pair of nonbase elements. -/
lemma exists_smashPair {m n : ℕ} (k : Fin (m * n + 1)) :
    ∃ i j, smashPair (m := m) (n := n) i j = k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
  · exact ⟨0, 0, by simp⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    exact ⟨a.succ, b.succ, smashPair_succ_succ a b⟩

/-- Smash of underlying maps, defined on the canonical decomposition. -/
def smashMap {m n m' n' : ℕ} (f : Fin (m + 1) → Fin (m' + 1)) (g : Fin (n + 1) → Fin (n' + 1))
    (k : Fin (m * n + 1)) : Fin (m' * n' + 1) :=
  if hk : k = 0 then 0 else
    smashPair (f (finProdFinEquiv.symm (k.pred hk)).1.succ)
      (g (finProdFinEquiv.symm (k.pred hk)).2.succ)

lemma smashMap_smashPair {m n m' n' : ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (g : Fin (n + 1) → Fin (n' + 1)) (hf : f 0 = 0) (hg : g 0 = 0)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    smashMap f g (smashPair i j) = smashPair (f i) (g j) := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · simp [smashMap, hf]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · simp [smashMap, hg]
  rw [smashPair_succ_succ]
  simp [smashMap, Fin.succ_ne_zero]

/-- The smash product `𝐦 ∧ 𝐧 = 𝐦𝐧` of finite pointed sets. -/
abbrev smashObj (X Y : FinPt) : FinPt := of (X.n * Y.n)

/-- The smash product of based maps. -/
def smashHom {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') : smashObj X Y ⟶ smashObj X' Y' :=
  ⟨smashMap f.toFun g.toFun, by simp [smashMap]⟩

@[simp] lemma smashHom_smashPair {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y')
    (i : X.Elt) (j : Y.Elt) :
    (smashHom f g).toFun (smashPair i j) = smashPair (f.toFun i) (g.toFun j) :=
  smashMap_smashPair _ _ f.map_zero g.map_zero i j

lemma smash_hom_ext {X Y Z : FinPt} {f g : smashObj X Y ⟶ Z}
    (h : ∀ i j, f.toFun (smashPair i j) = g.toFun (smashPair i j)) : f = g := by
  refine hom_ext fun k => ?_
  obtain ⟨i, j, rfl⟩ := exists_smashPair (m := X.n) (n := Y.n) k
  exact h i j

/-- The smash product as a bifunctor on `FinPt`. -/
@[simps]
def smash : FinPt × FinPt ⥤ FinPt where
  obj p := smashObj p.1 p.2
  map f := smashHom f.1 f.2
  map_id p := smash_hom_ext fun i j => by simp
  map_comp f g := smash_hom_ext fun i j => by simp

/-- The based inclusion `𝐧 → 𝐦 ∧ 𝐧`, `s ↦ x ∧ s`, for a fixed `x ∈ 𝐦`. -/
def smashLeft (X : FinPt) (x : X.Elt) (Y : FinPt) : Y ⟶ smashObj X Y :=
  ⟨fun s => smashPair x s, by simp⟩

@[simp] lemma smashLeft_toFun (X : FinPt) (x : X.Elt) (Y : FinPt) (s : Y.Elt) :
    (smashLeft X x Y).toFun s = smashPair x s := rfl

lemma smashLeft_zero (X Y : FinPt) : smashLeft X 0 Y = zeroHom _ _ := by
  exact hom_ext fun s => by simp [zeroHom]

lemma smashLeft_naturality {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') (x : X.Elt) :
    smashLeft X x Y ≫ smashHom f g = g ≫ smashLeft X' (f.toFun x) Y' := by
  exact hom_ext fun s => by simp

/-- The based inclusion `𝐦 → 𝐦 ∧ 𝐧`, `s ↦ s ∧ y`, for a fixed `y ∈ 𝐧`. -/
def smashRight (X Y : FinPt) (y : Y.Elt) : X ⟶ smashObj X Y :=
  ⟨fun s => smashPair s y, by simp⟩

@[simp] lemma smashRight_toFun (X Y : FinPt) (y : Y.Elt) (s : X.Elt) :
    (smashRight X Y y).toFun s = smashPair s y := rfl

lemma smashRight_naturality {X Y X' Y' : FinPt} (f : X ⟶ X') (g : Y ⟶ Y') (y : Y.Elt) :
    smashRight X Y y ≫ smashHom f g = f ≫ smashRight X' Y' (g.toFun y) := by
  exact hom_ext fun s => by simp

lemma eq_of_n_eq_zero {X : FinPt} (h : X.n = 0) : X = of 0 := FinPt.ext h

end FinPt

end StableAdams.GammaSpaceHomotopyTheory
