module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.CoaugmentedContraction
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.OrdinalShift
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Split augmented cosimplicial simplicial sets

Let `Z⁺` be a cosimplicial simplicial set augmented in degree `-1` by `A`
(`Z : CosimplicialObject.Augmented SSet`, `A = Z.left`, `Z^n = Z.right.obj ⦋n⦌`), with
coaugmentation `u = Z.hom.app ⦋0⦌ : A ⟶ Z^0` (so `u_n = Z.hom.app ⦋n⦌` and `u_n ≫ Z(α) = u_m`).
A *left splitting* (`LeftSplitting`) consists of simplicial maps `q₀ : Z^0 ⟶ A`,
`q n : Z^{n+1} ⟶ Z^n` with `q₀ u = 1` and
`q_{n+1} d^0 = 1`, `q_{n+1} d^{i+1} = d^i q_n` (`0 ≤ i ≤ n`, with `d^0 = u` on the right for
`n = i = 0`), `q_n s^{i+1} = s^i q_{n+1}` (`0 ≤ i < n`), `q_n s^0 = q_n q_{n+1}`; a *right
splitting* (`RightSplitting`) has instead `q_{n+1} d^{n+1} = 1`, `q_{n+1} d^i = d^i q_n`
(`0 ≤ i ≤ n`, again with `d^0 = u` for `n = i = 0`), `q_n s^i = s^i q_{n+1}` (`0 ≤ i < n`),
`q_n s^n = q_n q_{n+1}`. All equations are written in diagrammatic order (`f ≫ g = g ∘ f`).

In either case the actual augmentation `a : A ⟶ Tot Z` (`StableAdams.ArithmeticFractureSquare.Totalization.totLift`)
has the simplicial retraction `p` (`p ∘ a = 1`), and there is a simplicial homotopy
`Tot Z ⊗ Δ[1] ⟶ Tot Z` between `a ∘ p` and the identity, constant on the image of `a`; hence `a`
is a Kan–Quillen weak equivalence, with no fibrancy hypothesis.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SplitAugmentedTot

open SSet StableAdams.ArithmeticFractureSquare.Totalization

variable {A : SSet.{u}} {Z : CosimplicialObject SSet.{u}}
  (ε : (CosimplicialObject.const SSet.{u}).obj A ⟶ Z)

/-- A left splitting of the coaugmented cosimplicial object `ε : A ⟶ Z`
(`Z^{-1} = A`, `u = ε_0`). -/
structure LeftSplitting where
  /-- `q_0 : Z^0 ⟶ Z^{-1} = A`. -/
  q₀ : Z.obj ⦋0⦌ ⟶ A
  /-- `q_{n+1} : Z^{n+1} ⟶ Z^n`. -/
  q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌
  /-- `q_0 u = 1`. -/
  coaug_q₀ : coaug ε 0 ≫ q₀ = 𝟙 A
  /-- `q_{n+1} d^0 = 1`. -/
  δ_zero_q : ∀ n : ℕ, Z.δ 0 ≫ q n = 𝟙 _
  /-- `q_1 d^1 = u q_0` (the case `n = i = 0` of `q_{n+1} d^{i+1} = d^i q_n`, `d^0 = u`). -/
  δ_one_q_zero : Z.δ 1 ≫ q 0 = q₀ ≫ coaug ε 0
  /-- `q_{n+2} d^{i+1} = d^i q_{n+1}` for `0 ≤ i ≤ n + 1`. -/
  δ_succ_q : ∀ (n : ℕ) (i : Fin (n + 2)), Z.δ i.succ ≫ q (n + 1) = q n ≫ Z.δ i
  /-- `q_{n+1} s^{i+1} = s^i q_{n+2}` for `0 ≤ i < n + 1`. -/
  σ_succ_q : ∀ (n : ℕ) (i : Fin (n + 1)), Z.σ i.succ ≫ q n = q (n + 1) ≫ Z.σ i
  /-- `q_0 s^0 = q_0 q_1`. -/
  σ_zero_q₀ : Z.σ 0 ≫ q₀ = q 0 ≫ q₀
  /-- `q_{n+1} s^0 = q_{n+1} q_{n+2}`. -/
  σ_zero_q : ∀ n : ℕ, Z.σ 0 ≫ q n = q (n + 1) ≫ q n

/-- A right splitting of the coaugmented cosimplicial object `ε : A ⟶ Z`
(`Z^{-1} = A`, `u = ε_0`). -/
structure RightSplitting where
  /-- `q_0 : Z^0 ⟶ Z^{-1} = A`. -/
  q₀ : Z.obj ⦋0⦌ ⟶ A
  /-- `q_{n+1} : Z^{n+1} ⟶ Z^n`. -/
  q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌
  /-- `q_0 u = 1`. -/
  coaug_q₀ : coaug ε 0 ≫ q₀ = 𝟙 A
  /-- `q_{n+1} d^{n+1} = 1`. -/
  δ_last_q : ∀ n : ℕ, Z.δ (Fin.last (n + 1)) ≫ q n = 𝟙 _
  /-- `q_1 d^0 = u q_0` (the case `n = i = 0` of `q_{n+1} d^i = d^i q_n`, `d^0 = u`). -/
  δ_zero_q_zero : Z.δ 0 ≫ q 0 = q₀ ≫ coaug ε 0
  /-- `q_{n+2} d^i = d^i q_{n+1}` for `0 ≤ i ≤ n + 1`. -/
  δ_castSucc_q : ∀ (n : ℕ) (i : Fin (n + 2)), Z.δ i.castSucc ≫ q (n + 1) = q n ≫ Z.δ i
  /-- `q_{n+1} s^i = s^i q_{n+2}` for `0 ≤ i < n + 1`. -/
  σ_castSucc_q : ∀ (n : ℕ) (i : Fin (n + 1)), Z.σ i.castSucc ≫ q n = q (n + 1) ≫ Z.σ i
  /-- `q_0 s^0 = q_0 q_1`. -/
  σ_zero_q₀ : Z.σ 0 ≫ q₀ = q 0 ≫ q₀
  /-- `q_{n+1} s^{n+1} = q_{n+1} q_{n+2}`. -/
  σ_last_q : ∀ n : ℕ, Z.σ (Fin.last (n + 1)) ≫ q n = q (n + 1) ≫ q n

/-! ### `q`-naturality via the generation theorem -/

section Generation

variable {ε}

/-- The property `W(α) : q_{m+1} Z(α') = Z(α) q_{n+1}` for a shift `α ↦ α'`. -/
def shiftProp (q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌)
    (shift : ∀ {n m : ℕ}, (⦋n⦌ ⟶ ⦋m⦌) → (⦋n + 1⦌ ⟶ ⦋m + 1⦌)) :
    MorphismProperty SimplexCategory :=
  fun x y α => Z.map (shift (n := x.len) (m := y.len) α) ≫ q y.len = q x.len ≫ Z.map α

lemma shiftProp_eq_top (q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌)
    (shift : ∀ {n m : ℕ}, (⦋n⦌ ⟶ ⦋m⦌) → (⦋n + 1⦌ ⟶ ⦋m + 1⦌))
    (shift_id : ∀ n : ℕ, shift (𝟙 ⦋n⦌) = 𝟙 _)
    (shift_comp : ∀ {n m l : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) (β : ⦋m⦌ ⟶ ⦋l⦌),
      shift (α ≫ β) = shift α ≫ shift β)
    (hδ : ∀ {n : ℕ} (i : Fin (n + 2)),
      Z.map (shift (SimplexCategory.δ i)) ≫ q (n + 1) = q n ≫ Z.map (SimplexCategory.δ i))
    (hσ : ∀ {n : ℕ} (i : Fin (n + 1)),
      Z.map (shift (SimplexCategory.σ i)) ≫ q n = q (n + 1) ≫ Z.map (SimplexCategory.σ i)) :
    shiftProp q shift = ⊤ := by
  have : (shiftProp q shift).IsMultiplicative :=
    { id_mem x := by
        change Z.map (shift (𝟙 ⦋x.len⦌)) ≫ q x.len = q x.len ≫ Z.map (𝟙 _)
        rw [shift_id, Z.map_id, Z.map_id, Category.id_comp, Category.comp_id]
      comp_mem {x y w} α β hα hβ := by
        change Z.map (shift (n := x.len) (m := w.len) (α ≫ β)) ≫ q w.len =
          q x.len ≫ Z.map (α ≫ β)
        change Z.map (shift (n := x.len) (m := y.len) α) ≫ q y.len = q x.len ≫ Z.map α at hα
        change Z.map (shift (n := y.len) (m := w.len) β) ≫ q w.len = q y.len ≫ Z.map β at hβ
        rw [shift_comp (n := x.len) (m := y.len) (l := w.len), Z.map_comp, Z.map_comp,
          Category.assoc, hβ, ← Category.assoc, hα, Category.assoc] }
  exact SimplexCategory.morphismProperty_eq_top _ (fun i => hδ i) (fun i => hσ i)

lemma map_shift_q_of_eq_top {q : ∀ n : ℕ, Z.obj ⦋n + 1⦌ ⟶ Z.obj ⦋n⦌}
    {shift : ∀ {n m : ℕ}, (⦋n⦌ ⟶ ⦋m⦌) → (⦋n + 1⦌ ⟶ ⦋m + 1⦌)} (h : shiftProp q shift = ⊤)
    {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : Z.map (shift α) ≫ q m = q n ≫ Z.map α := by
  have : shiftProp q shift α := by rw [h]; trivial
  exact this

end Generation

namespace LeftSplitting

variable {ε} (s : LeftSplitting ε)

/-- `q_{m+1} Z(α^+) = Z(α) q_{n+1}` for every ordinal map `α : [n] ⟶ [m]`. -/
theorem map_shiftL_q {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : Z.map (shiftL α) ≫ s.q m = s.q n ≫ Z.map α :=
  map_shift_q_of_eq_top (shiftProp_eq_top s.q shiftL shiftL_id shiftL_comp
    (fun i => by rw [shiftL_δ]; exact s.δ_succ_q _ i)
    (fun i => by rw [shiftL_σ]; exact s.σ_succ_q _ i)) α

/-- The vertex `0` of `[n+1]`. -/
abbrev vert (n : ℕ) : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0

/-- `q_{n+1} Z(v^0_n) = u_n q_0`. -/
theorem map_vert_q (n : ℕ) : Z.map (vert n) ≫ s.q n = s.q₀ ≫ coaug ε n := by
  induction n with
  | zero =>
    have h : vert 0 = SimplexCategory.δ 1 := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [h]
    exact s.δ_one_q_zero
  | succ n ih =>
    have h : vert (n + 1) = vert n ≫ SimplexCategory.δ (Fin.last (n + 2)) :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have h' : Z.map (SimplexCategory.δ (Fin.last (n + 2))) ≫ s.q (n + 1) =
        s.q n ≫ Z.map (SimplexCategory.δ (Fin.last (n + 1))) := by
      have := s.map_shiftL_q (SimplexCategory.δ (Fin.last (n + 1)))
      rwa [shiftL_δ, Fin.succ_last] at this
    rw [h, Z.map_comp, Category.assoc, h', ← Category.assoc, ih, Category.assoc, coaug_map]

/-- The contraction data of a left splitting: `α ↦ α^+`, `κ = κL`, identity endpoint `1`. -/
def core : Core ε where
  q₀ := s.q₀
  q := s.q
  coaug_q₀ := s.coaug_q₀
  shift := shiftL
  map_shift_q := s.map_shiftL_q
  κ := κL
  κ_shift := κL_shift
  eId := 1
  eV := 0
  face _ := SimplexCategory.δ 0
  const_eId_κ := const_one_κL
  map_face_q := s.δ_zero_q
  vert := vert
  const_eV_κ := const_zero_κL
  map_vert_q := s.map_vert_q

/-- The retraction `p : Tot Z ⟶ A`. -/
abbrev retraction : Tot.obj Z ⟶ A := s.core.retraction

/-- The homotopy `H : a ∘ p ≃ 1`, given at `(z, λ)` by
`H_n(z, λ)(s, v) = q_{n+1} z_{n+1}(s, κ_n(λ s, v))`. -/
def homotopy : SSet.Homotopy (s.retraction ≫ augmentation ε) (𝟙 (Tot.obj Z)) :=
  s.core.homotopyOfOne rfl rfl

lemma homotopy_h : s.homotopy.h = s.core.homotopyMap := rfl

end LeftSplitting

namespace RightSplitting

variable {ε} (s : RightSplitting ε)

/-- `q_{m+1} Z(α^-) = Z(α) q_{n+1}` for every ordinal map `α : [n] ⟶ [m]`. -/
theorem map_shiftR_q {n m : ℕ} (α : ⦋n⦌ ⟶ ⦋m⦌) : Z.map (shiftR α) ≫ s.q m = s.q n ≫ Z.map α :=
  map_shift_q_of_eq_top (shiftProp_eq_top s.q shiftR shiftR_id shiftR_comp
    (fun i => by rw [shiftR_δ]; exact s.δ_castSucc_q _ i)
    (fun i => by rw [shiftR_σ]; exact s.σ_castSucc_q _ i)) α

/-- The final vertex `n + 1` of `[n+1]`. -/
abbrev vert (n : ℕ) : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))

/-- `q_{n+1} Z(v^last_n) = u_n q_0`. -/
theorem map_vert_q (n : ℕ) : Z.map (vert n) ≫ s.q n = s.q₀ ≫ coaug ε n := by
  induction n with
  | zero =>
    have h : vert 0 = SimplexCategory.δ 0 := SimplexCategory.Hom.ext_zero_left _ _ rfl
    rw [h]
    exact s.δ_zero_q_zero
  | succ n ih =>
    have h : vert (n + 1) = vert n ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    have h' : Z.map (SimplexCategory.δ 0) ≫ s.q (n + 1) =
        s.q n ≫ Z.map (SimplexCategory.δ (0 : Fin (n + 2))) := by
      have := s.map_shiftR_q (SimplexCategory.δ (0 : Fin (n + 2)))
      rwa [shiftR_δ, Fin.castSucc_zero] at this
    rw [h, Z.map_comp, Category.assoc, h', ← Category.assoc, ih, Category.assoc, coaug_map]

/-- The contraction data of a right splitting: `α ↦ α^-`, `κ = κR`, identity endpoint `0`. -/
def core : Core ε where
  q₀ := s.q₀
  q := s.q
  coaug_q₀ := s.coaug_q₀
  shift := shiftR
  map_shift_q := s.map_shiftR_q
  κ := κR
  κ_shift := κR_shift
  eId := 0
  eV := 1
  face n := SimplexCategory.δ (Fin.last (n + 1))
  const_eId_κ := const_zero_κR
  map_face_q := s.δ_last_q
  vert := vert
  const_eV_κ := const_one_κR
  map_vert_q := s.map_vert_q

/-- The retraction `p : Tot Z ⟶ A`. -/
abbrev retraction : Tot.obj Z ⟶ A := s.core.retraction

/-- The homotopy `H : 1 ≃ a ∘ p`, given at `(z, λ)` by
`H_n(z, λ)(s, v) = q_{n+1} z_{n+1}(s, κ_n(λ s, v))`. -/
def homotopy : SSet.Homotopy (𝟙 (Tot.obj Z)) (s.retraction ≫ augmentation ε) :=
  s.core.homotopyOfZero rfl rfl

lemma homotopy_h : s.homotopy.h = s.core.homotopyMap := rfl

end RightSplitting

/-! ### The package -/

open StableAdams.SectionedFibrationClassification.SimpWeak StableAdams.GammaSpaceHomotopyTheory in
/-- From contraction data: retraction, homotopy fixing the image, weak equivalence. -/
theorem Core.isWeakEquivalence (c : Core ε)
    (hH : SimpHomotopic (c.retraction ≫ augmentation ε) (𝟙 _)) :
    SSetW.IsWeakEquivalence (augmentation ε) := by
  have h1 : SimpHomotopic (augmentation ε ≫ c.retraction) (𝟙 A) := by
    rw [c.augmentation_retraction]; exact Relation.EqvGen.refl _
  exact (StableAdams.SectionedFibrationClassification.simplicial_homotopy_equivalence_weak _ _ h1 hH).1

open StableAdams.SectionedFibrationClassification.SimpWeak StableAdams.GammaSpaceHomotopyTheory in
/-- Let `Z` be a cosimplicial simplicial
set augmented by `A = Z.left` (Mathlib's `CosimplicialObject.Augmented SSet`, coaugmentation
`Z.hom`), and `a = augmentation Z.hom : A ⟶ Tot Z` the actual augmentation map
`x ↦ (u_n x)_n`.

* For a **left splitting** `s`: the retraction `p` satisfies `a ≫ p = 𝟙 A` (`p ∘ a = 1`); `H`
  is a simplicial homotopy `Tot Z ⊗ Δ[1] ⟶ Tot Z` from `p ≫ a` (`a ∘ p`) to `𝟙`, constant on the
  image of `a` (`(a ▷ Δ[1]) ≫ H = fst ≫ a`); and `a` is a Kan–Quillen weak equivalence.
* For a **right splitting** `s`: the same, with a homotopy from `𝟙` to `p ≫ a`.

No fibrancy hypothesis. -/
theorem split_augmented_cosimplicial_totalization (Z : CosimplicialObject.Augmented SSet.{u}) :
    (∀ s : LeftSplitting Z.hom,
      augmentation Z.hom ≫ s.retraction = 𝟙 Z.left ∧
      (augmentation Z.hom ▷ Δ[1]) ≫ s.homotopy.h = fst _ _ ≫ augmentation Z.hom ∧
      SSetW.IsWeakEquivalence (augmentation Z.hom)) ∧
    (∀ s : RightSplitting Z.hom,
      augmentation Z.hom ≫ s.retraction = 𝟙 Z.left ∧
      (augmentation Z.hom ▷ Δ[1]) ≫ s.homotopy.h = fst _ _ ≫ augmentation Z.hom ∧
      SSetW.IsWeakEquivalence (augmentation Z.hom)) := by
  refine ⟨fun s => ⟨s.core.augmentation_retraction,
    s.core.augmentation_whiskerRight_homotopyMap, ?_⟩,
    fun s => ⟨s.core.augmentation_retraction,
    s.core.augmentation_whiskerRight_homotopyMap, ?_⟩⟩
  · exact s.core.isWeakEquivalence _
      (SimpHomotopic.of_homotopy s.homotopy)
  · exact s.core.isWeakEquivalence _
      (Relation.EqvGen.symm _ _ (SimpHomotopic.of_homotopy s.homotopy))

end StableAdams.ArithmeticFractureSquare.SplitAugmentedTot
