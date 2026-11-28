module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonad
public import Mathlib.Algebra.Group.End
import Mathlib.Data.Finsupp.SMul

@[expose] public section

/-!
# Coherent products on the affine monad

`m(a, b) = Σ_{x,y} aₓ b_y [(x, y)]`.
-/

open Finsupp

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Affine

variable {R : Type u} [CommRing R] {X Y Z : Type u}

/-- The bilinear product `R[X] × R[Y] → R[X × Y]`. -/
def pair (a : X →₀ R) (b : Y →₀ R) : X × Y →₀ R :=
  a.sum fun x c => b.sum fun y d => single (x, y) (c * d)

theorem pair_zero_left (b : Y →₀ R) : pair (0 : X →₀ R) b = 0 := by simp [pair]

theorem pair_zero_right (a : X →₀ R) : pair a (0 : Y →₀ R) = 0 := by simp [pair]

theorem pair_add_left (a a' : X →₀ R) (b : Y →₀ R) : pair (a + a') b = pair a b + pair a' b :=
  sum_add_index' (fun _ => by simp) fun _ _ _ => by
    rw [← sum_add]; congr; funext y d; rw [add_mul, single_add]

theorem pair_add_right (a : X →₀ R) (b b' : Y →₀ R) : pair a (b + b') = pair a b + pair a b' := by
  unfold pair
  rw [← sum_add]
  congr
  funext x c
  exact sum_add_index' (fun _ => by simp) fun _ _ _ => by rw [mul_add, single_add]

theorem pair_single (x : X) (c : R) (y : Y) (d : R) :
    pair (single x c) (single y d) = single (x, y) (c * d) := by
  simp [pair]

theorem pair_smul_left (r : R) (a : X →₀ R) (b : Y →₀ R) : pair (r • a) b = r • pair a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pair_zero_left]
  | add a a' ha ha' => rw [smul_add, pair_add_left, pair_add_left, ha, ha', smul_add]
  | single x c =>
    induction b using Finsupp.induction_linear with
    | zero => simp [pair_zero_right]
    | add b b' hb hb' => rw [pair_add_right, pair_add_right, hb, hb', smul_add]
    | single y d => rw [smul_single, pair_single, pair_single, smul_single, smul_eq_mul, smul_eq_mul,
        mul_assoc]

theorem pair_smul_right (r : R) (a : X →₀ R) (b : Y →₀ R) : pair a (r • b) = r • pair a b := by
  induction a using Finsupp.induction_linear with
  | zero => simp [pair_zero_left]
  | add a a' ha ha' => rw [pair_add_left, pair_add_left, ha, ha', smul_add]
  | single x c =>
    induction b using Finsupp.induction_linear with
    | zero => simp [pair_zero_right]
    | add b b' hb hb' => rw [smul_add, pair_add_right, pair_add_right, hb, hb', smul_add]
    | single y d => rw [smul_single, pair_single, pair_single, smul_single, smul_eq_mul, smul_eq_mul,
        mul_left_comm]

/-- A property of `pair a b` holding on basis vectors and closed under the bilinear operations. -/
theorem pair_induction {P : (X →₀ R) → (Y →₀ R) → Prop}
    (h0l : ∀ b, P 0 b) (h0r : ∀ a, P a 0)
    (hal : ∀ a a' b, P a b → P a' b → P (a + a') b)
    (har : ∀ a b b', P a b → P a b' → P a (b + b'))
    (hs : ∀ x c y d, P (single x c) (single y d)) (a : X →₀ R) (b : Y →₀ R) : P a b := by
  induction a using Finsupp.induction_linear with
  | zero => exact h0l b
  | add a a' ha ha' => exact hal a a' b ha ha'
  | single x c =>
    induction b using Finsupp.induction_linear with
    | zero => exact h0r _
    | add b b' hb hb' => exact har _ b b' hb hb'
    | single y d => exact hs x c y d

theorem aug_pair (a : X →₀ R) (b : Y →₀ R) : aug R (pair a b) = aug R a * aug R b := by
  refine pair_induction (P := fun a b => aug R (pair a b) = aug R a * aug R b) ?_ ?_ ?_ ?_ ?_ a b
  · intro b; simp [pair_zero_left, aug]
  · intro a; simp [pair_zero_right, aug]
  · intro a a' b h h'; rw [pair_add_left, aug_add, aug_add, h, h', add_mul]
  · intro a b b' h h'; rw [pair_add_right, aug_add, aug_add, h, h', mul_add]
  · intro x c y d; rw [pair_single, aug_single, aug_single, aug_single]

/-- The product map `m : A_R X × A_R Y → A_R (X × Y)`. -/
def mprod (a : A R X) (b : A R Y) : A R (X × Y) :=
  ⟨pair a.1 b.1, by rw [aug_pair, a.2, b.2, mul_one]⟩

theorem mapDomain_pair' {X' Y' : Type u} (f : X → X') (g : Y → Y') (a : X →₀ R) (b : Y →₀ R) :
    mapDomain (Prod.map f g) (pair a b) = pair (mapDomain f a) (mapDomain g b) := by
  refine pair_induction (P := fun a b =>
    mapDomain (Prod.map f g) (pair a b) = pair (mapDomain f a) (mapDomain g b)) ?_ ?_ ?_ ?_ ?_ a b
  · intro b; simp [pair_zero_left]
  · intro a; simp [pair_zero_right]
  · intro a a' b h h'; rw [pair_add_left, mapDomain_add, h, h', mapDomain_add, pair_add_left]
  · intro a b b' h h'; rw [pair_add_right, mapDomain_add, h, h', mapDomain_add, pair_add_right]
  · intro x c y d; simp [pair_single, mapDomain_single]

/-- Naturality in both sets. -/
theorem Amap_mprod {X' Y' : Type u} (f : X → X') (g : Y → Y') (a : A R X) (b : A R Y) :
    Amap (Prod.map f g) (mprod a b) = mprod (Amap f a) (Amap g b) :=
  Subtype.ext (mapDomain_pair' f g a.1 b.1)

theorem mapDomain_fst_pair (a : X →₀ R) (b : Y →₀ R) :
    mapDomain Prod.fst (pair a b) = aug R b • a := by
  refine pair_induction (P := fun a b => mapDomain Prod.fst (pair a b) = aug R b • a) ?_ ?_ ?_ ?_ ?_ a b
  · intro b; simp [pair_zero_left]
  · intro a; simp [pair_zero_right, aug]
  · intro a a' b h h'; rw [pair_add_left, mapDomain_add, h, h', smul_add]
  · intro a b b' h h'; rw [pair_add_right, mapDomain_add, h, h', aug_add, add_smul]
  · intro x c y d; rw [pair_single, mapDomain_single, aug_single, smul_single, smul_eq_mul, mul_comm]

theorem mapDomain_snd_pair (a : X →₀ R) (b : Y →₀ R) :
    mapDomain Prod.snd (pair a b) = aug R a • b := by
  refine pair_induction (P := fun a b => mapDomain Prod.snd (pair a b) = aug R a • b) ?_ ?_ ?_ ?_ ?_ a b
  · intro b; simp [pair_zero_left, aug]
  · intro a; simp [pair_zero_right]
  · intro a a' b h h'; rw [pair_add_left, mapDomain_add, h, h', aug_add, add_smul]
  · intro a b b' h h'; rw [pair_add_right, mapDomain_add, h, h', smul_add]
  · intro x c y d; rw [pair_single, mapDomain_single, aug_single, smul_single, smul_eq_mul]

/-- Strict projection identities. -/
theorem Amap_fst_mprod (a : A R X) (b : A R Y) : Amap (Prod.fst : X × Y → X) (mprod a b) = a :=
  Subtype.ext (by
    change mapDomain Prod.fst (pair a.1 b.1) = a.1
    rw [mapDomain_fst_pair, b.2, one_smul])

theorem Amap_snd_mprod (a : A R X) (b : A R Y) : Amap (Prod.snd : X × Y → Y) (mprod a b) = b :=
  Subtype.ext (by
    change mapDomain Prod.snd (pair a.1 b.1) = b.1
    rw [mapDomain_snd_pair, a.2, one_smul])

/-- Compatibility with the unit. -/
theorem mprod_unit (x : X) (y : Y) : mprod (unit (R := R) x) (unit y) = unit (x, y) :=
  Subtype.ext (by simp [mprod, unit, pair_single])

theorem flat_mapDomain_mprod (u : A R X →₀ R) (v : A R Y →₀ R) :
    flat (mapDomain (fun p : A R X × A R Y => mprod p.1 p.2) (pair u v)) = pair (flat u) (flat v) := by
  refine pair_induction (P := fun u v =>
    flat (mapDomain (fun p : A R X × A R Y => mprod p.1 p.2) (pair u v)) = pair (flat u) (flat v))
    ?_ ?_ ?_ ?_ ?_ u v
  · intro v; simp [pair_zero_left, flat]
  · intro u; simp [pair_zero_right, flat]
  · intro u u' v h h'; rw [pair_add_left, mapDomain_add, flat_add, h, h', flat_add, pair_add_left]
  · intro u v v' h h'; rw [pair_add_right, mapDomain_add, flat_add, h, h', flat_add, pair_add_right]
  · intro a c b d
    rw [pair_single, mapDomain_single, flat_single, flat_single, flat_single, pair_smul_left,
      pair_smul_right, smul_smul]
    rfl

/-- Compatibility with the multiplication: `μ A(m) m = m (μ × μ)`. -/
theorem mult_Amap_mprod (u : A R (A R X)) (v : A R (A R Y)) :
    mult (Amap (fun p : A R X × A R Y => (mprod p.1 p.2 : A R (X × Y))) (mprod u v)) =
      mprod (mult u) (mult v) :=
  Subtype.ext (flat_mapDomain_mprod u.1 v.1)

theorem mapDomain_assoc_pair (a : X →₀ R) (b : Y →₀ R) (c : Z →₀ R) :
    mapDomain (Equiv.prodAssoc X Y Z) (pair (pair a b) c) = pair a (pair b c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp [pair_zero_right]
  | add c c' hc hc' => rw [pair_add_right, mapDomain_add, hc, hc', pair_add_right, pair_add_right]
  | single z e =>
    refine pair_induction (P := fun a b => mapDomain (Equiv.prodAssoc X Y Z)
      (pair (pair a b) (single z e)) = pair a (pair b (single z e))) ?_ ?_ ?_ ?_ ?_ a b
    · intro b; simp [pair_zero_left]
    · intro a; simp [pair_zero_left, pair_zero_right]
    · intro a a' b h h'; rw [pair_add_left, pair_add_left, mapDomain_add, h, h', pair_add_left]
    · intro a b b' h h'
      rw [pair_add_right, pair_add_left, mapDomain_add, h, h', pair_add_left, pair_add_right]
    · intro x c y d
      rw [pair_single, pair_single, mapDomain_single, pair_single, pair_single, mul_assoc]
      rfl

/-- Associativity under the usual identification. -/
theorem Amap_assoc_mprod (a : A R X) (b : A R Y) (c : A R Z) :
    Amap (Equiv.prodAssoc X Y Z) (mprod (mprod a b) c) = mprod a (mprod b c) :=
  Subtype.ext (mapDomain_assoc_pair a.1 b.1 c.1)

end StableAdams.ArithmeticFractureSquare.Affine

end
