module

public import Mathlib.CategoryTheory.Monoidal.Category

@[expose] public section

/-!
# The integer sphere family of an invertible object

In a monoidal category `C` with objects `L`, `L'` and isomorphisms `e : L' ⊗ L ≅ 𝟙`, `c : L ⊗ L' ≅ 𝟙`:

* `tensorLeftEquiv`: `L ⊗ -` is an autoequivalence (inverse `L' ⊗ -`), so `L ◁ -` is bijective on morphisms;
* `pw A n = A ⊗ (A ⊗ ⋯ 𝟙)`, the sphere family **`S q`** (`S n = pw L n`, `S (-n-1) = pw L' (n+1)`) and the shift
  isomorphisms **`θ q : S (q + 1) ≅ L ⊗ S q`**;
* **`ε i j : S (i + j) ≅ S i ⊗ S j`**, with `ε 0 j = λ⁻¹` and the left recursion **`ε_succ`**
  `ε (i+1) j = θ (i+j) ≫ L ◁ ε i j ≫ α⁻¹ ≫ θ i⁻¹ ▷ S j` for every `i : ℤ` (by definition for `i ≥ 0`, through
  the full faithfulness of `L ◁ -` for `i < 0`).
No braiding is used.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object with a two-sided tensor inverse. -/
structure InvData (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  L : C
  L' : C
  e : L' ⊗ L ≅ 𝟙_ C
  c : L ⊗ L' ≅ 𝟙_ C

namespace InvData

variable (D : InvData C)

/-- `L ⊗ -` is an autoequivalence. -/
def tensorLeftEquiv : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorLeft D.L) (tensorLeft D.L')
    (NatIso.ofComponents (fun X => (λ_ X).symm ≪≫ whiskerRightIso D.e.symm X ≪≫ α_ D.L' D.L X)
      (fun {X Y} f => by
        change f ≫ ((λ_ Y).inv ≫ D.e.inv ▷ Y ≫ (α_ D.L' D.L Y).hom) =
          ((λ_ X).inv ≫ D.e.inv ▷ X ≫ (α_ D.L' D.L X).hom) ≫ D.L' ◁ D.L ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]
        simp only [Category.assoc]))
    (NatIso.ofComponents (fun X => (α_ D.L D.L' X).symm ≪≫ whiskerRightIso D.c X ≪≫ λ_ X)
      (fun {X Y} f => by
        change D.L ◁ D.L' ◁ f ≫ ((α_ D.L D.L' Y).inv ≫ D.c.hom ▷ Y ≫ (λ_ Y).hom) =
          ((α_ D.L D.L' X).inv ≫ D.c.hom ▷ X ≫ (λ_ X).hom) ≫ f
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
        simp only [Category.assoc]))

/-- `L ◁ -` is fully faithful. -/
def ff : (tensorLeft D.L).FullyFaithful := D.tensorLeftEquiv.fullyFaithfulFunctor

/-- Iterated tensor powers `A ⊗ (A ⊗ ⋯ 𝟙)`. -/
def pw (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => A ⊗ pw A n

/-- **The sphere family.** -/
def S : ℤ → C
  | Int.ofNat n => pw D.L n
  | Int.negSucc n => pw D.L' (n + 1)

theorem S_ofNat (n : ℕ) : D.S (n : ℤ) = pw D.L n := rfl

theorem S_negSucc (n : ℕ) : D.S (Int.negSucc n) = pw D.L' (n + 1) := rfl

/-- The shift isomorphisms `S (q + 1) ≅ L ⊗ S q`. -/
def θ : (q : ℤ) → (D.S (q + 1) ≅ D.L ⊗ D.S q)
  | Int.ofNat n => eqToIso (show D.S (Int.ofNat n + 1) = D.L ⊗ pw D.L n from rfl)
  | Int.negSucc 0 => eqToIso (show D.S (Int.negSucc 0 + 1) = 𝟙_ C from rfl) ≪≫ D.c.symm ≪≫
      whiskerLeftIso D.L (ρ_ D.L').symm
  | Int.negSucc (n + 1) => eqToIso (show D.S (Int.negSucc (n + 1) + 1) = pw D.L' (n + 1) from rfl) ≪≫
      (λ_ _).symm ≪≫ whiskerRightIso D.c.symm _ ≪≫ α_ D.L D.L' (pw D.L' (n + 1))

/-- The shift isomorphism at an explicit target index. -/
def θh (q k : ℤ) (h : q + 1 = k) : D.S k ≅ D.L ⊗ D.S q := eqToIso (congrArg D.S h.symm) ≪≫ D.θ q

/-- `ε` for nonnegative first index. -/
def εPos : (n : ℕ) → (j k : ℤ) → ((n : ℤ) + j = k) → (D.S k ≅ D.S n ⊗ D.S j)
  | 0, j, k, h => eqToIso (congrArg D.S (by omega : k = j)) ≪≫ (λ_ (D.S j)).symm
  | n + 1, j, k, h => D.θh ((n : ℤ) + j) k (by omega) ≪≫ whiskerLeftIso D.L (εPos n j ((n : ℤ) + j) rfl) ≪≫
      (α_ D.L (D.S n) (D.S j)).symm ≪≫ whiskerRightIso (D.θh n ((n + 1 : ℕ) : ℤ) (by omega)).symm (D.S j)

/-- `ε` for negative first index, through the full faithfulness of `L ◁ -`. -/
def εNeg : (n : ℕ) → (j k : ℤ) → (Int.negSucc n + j = k) → (D.S k ≅ D.S (Int.negSucc n) ⊗ D.S j)
  | 0, j, k, h => D.ff.preimageIso ((D.θh k (k + 1) rfl).symm ≪≫
      (D.εPos 0 j (k + 1) (by omega) ≪≫
        whiskerRightIso (eqToIso (congrArg D.S (by omega : ((0 : ℕ) : ℤ) = Int.negSucc 0 + 1))) (D.S j)) ≪≫
      whiskerRightIso (D.θh (Int.negSucc 0) (Int.negSucc 0 + 1) rfl) (D.S j) ≪≫
      α_ D.L (D.S (Int.negSucc 0)) (D.S j))
  | n + 1, j, k, h => D.ff.preimageIso ((D.θh k (k + 1) rfl).symm ≪≫
      (εNeg n j (k + 1) (by omega) ≪≫
        whiskerRightIso (eqToIso (congrArg D.S (by omega : Int.negSucc n = Int.negSucc (n + 1) + 1))) (D.S j)) ≪≫
      whiskerRightIso (D.θh (Int.negSucc (n + 1)) (Int.negSucc (n + 1) + 1) rfl) (D.S j) ≪≫
      α_ D.L (D.S (Int.negSucc (n + 1))) (D.S j))

/-- **The coherent family** `ε i j : S k ≅ S i ⊗ S j` (`i + j = k`). -/
def εh : (i j k : ℤ) → (i + j = k) → (D.S k ≅ D.S i ⊗ D.S j)
  | Int.ofNat n => D.εPos n
  | Int.negSucc n => D.εNeg n

theorem εPos_cast (n : ℕ) (j : ℤ) {k k' : ℤ} (h : (n : ℤ) + j = k) (h' : (n : ℤ) + j = k') :
    (D.εPos n j k' h').hom = eqToHom (congrArg D.S (h'.symm.trans h)) ≫ (D.εPos n j k h).hom := by
  subst h; subst h'; simp

theorem εNeg_cast (n : ℕ) (j : ℤ) {k k' : ℤ} (h : Int.negSucc n + j = k) (h' : Int.negSucc n + j = k') :
    (D.εNeg n j k' h').hom = eqToHom (congrArg D.S (h'.symm.trans h)) ≫ (D.εNeg n j k h).hom := by
  subst h; subst h'; simp

theorem θh_hom_inv (q : ℤ) {k k' : ℤ} (h : q + 1 = k) (h' : q + 1 = k') :
    (D.θh q k h).hom ≫ (D.θh q k' h').inv = eqToHom (congrArg D.S (h.symm.trans h')) := by
  subst h; subst h'; simp [θh]

/-- **The left recursion of `ε`**, for every `i : ℤ`. -/
theorem ε_succ (i j k : ℤ) (h : i + 1 + j = k) :
    (D.εh (i + 1) j k h).hom = (D.θh (i + j) k (by omega)).hom ≫ D.L ◁ (D.εh i j (i + j) rfl).hom ≫
      (α_ D.L (D.S i) (D.S j)).inv ≫ (D.θh i (i + 1) rfl).inv ▷ D.S j := by
  rcases i with n | n
  · rfl
  · rcases n with _ | n
    · have hX := D.ff.map_preimage (((D.θh (Int.negSucc 0 + j) (Int.negSucc 0 + j + 1) rfl).symm ≪≫
        (D.εPos 0 j (Int.negSucc 0 + j + 1) (by omega) ≪≫
          whiskerRightIso (eqToIso (congrArg D.S (by omega : ((0 : ℕ) : ℤ) = Int.negSucc 0 + 1))) (D.S j)) ≪≫
        whiskerRightIso (D.θh (Int.negSucc 0) (Int.negSucc 0 + 1) rfl) (D.S j) ≪≫
        α_ D.L (D.S (Int.negSucc 0)) (D.S j)).hom)
      change D.L ◁ (D.εNeg 0 j (Int.negSucc 0 + j) rfl).hom = _ at hX
      change (D.εPos 0 j k h).hom = _
      change _ = _ ≫ D.L ◁ (D.εNeg 0 j (Int.negSucc 0 + j) rfl).hom ≫ _
      rw [hX]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, eqToIso.hom, Category.assoc,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
        eqToHom_refl]
      rw [← Category.assoc, θh_hom_inv]
      conv_rhs => rw [D.εPos_cast 0 j h]
      simp
    · have hX := D.ff.map_preimage (((D.θh (Int.negSucc (n + 1) + j) (Int.negSucc (n + 1) + j + 1) rfl).symm ≪≫
        (D.εNeg n j (Int.negSucc (n + 1) + j + 1) (by omega) ≪≫
          whiskerRightIso (eqToIso (congrArg D.S (by omega : Int.negSucc n = Int.negSucc (n + 1) + 1))) (D.S j)) ≪≫
        whiskerRightIso (D.θh (Int.negSucc (n + 1)) (Int.negSucc (n + 1) + 1) rfl) (D.S j) ≪≫
        α_ D.L (D.S (Int.negSucc (n + 1))) (D.S j)).hom)
      change D.L ◁ (D.εNeg (n + 1) j (Int.negSucc (n + 1) + j) rfl).hom = _ at hX
      change (D.εNeg n j k h).hom = _
      change _ = _ ≫ D.L ◁ (D.εNeg (n + 1) j (Int.negSucc (n + 1) + j) rfl).hom ≫ _
      rw [hX]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, eqToIso.hom, Category.assoc,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id,
        eqToHom_refl]
      rw [← Category.assoc, θh_hom_inv]
      conv_rhs => rw [D.εNeg_cast n j h]
      simp

/-- The left unitor, typed with `S 0`. -/
def lamS (X : C) : X ⟶ D.S 0 ⊗ X := (λ_ X).inv

theorem ε_zero (j k : ℤ) (h : 0 + j = k) :
    (D.εh 0 j k h).hom = eqToHom (congrArg D.S (by omega : k = j)) ≫ D.lamS (D.S j) := rfl

end InvData

end StableAdams.AlgebraicPermutativeCategories.CoefProduct
