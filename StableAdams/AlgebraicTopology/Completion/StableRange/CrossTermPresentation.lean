module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.GroupTheory.Divisible
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The relations among the products `([a] - [0]) ([b] - [0])` over a field of characteristic zero

Let `R` be a field of characteristic zero and `V` an `R`-module. In the free module `R[V × V]`,

* `F2 a b = [(a, b)] - [(a, 0)] - [(0, b)] + [(0, 0)]` (the tensor `([a] - [0]) ⊗ ([b] - [0])` of
  `R[V] ⊗ R[V] = R[V × V]`);
* `crossSub V` is the joint kernel of the two "forget a coordinate" pushforwards
  `(a, b) ↦ (0, b)`, `(a, b) ↦ (a, 0)` (the cross term `I ⊗ I`); it is spanned by the `F2 a b`;
* `addPush = mapDomain (+)` sends `F2 a b` to `E(a, b) = [a + b] - [a] - [b] + [0]`;
* `relSub V` is spanned by the symmetry relations `F2 a b - F2 b a` and the cocycle relations
  `F2 a b + F2 (a + b) c - F2 a (b + c) - F2 b c`.

**`mem_relSub_of_addPush_eq_zero`**: an element of the cross term killed by `mapDomain (+)` lies in
`relSub V`. Proof: in `Q = R[V × V] / relSub`, `e(a, b) = [F2 a b]` is a normalized symmetric
`2`-cocycle on `V`; the twisted group `Q ×_e V` is an abelian group extension of `V` by `Q`, and
`Q` is divisible (an `R`-module, `char R = 0`), hence an injective `ℤ`-module (Baer), so the
extension splits: `e(a, b) = g a + g b - g (a + b)` for some `g : V → Q`. The `R`-linear map
`ψ = Σ cᵥ g v` on `R[V]` then satisfies `[w] = -ψ (mapDomain (+) w)` on the cross term.

This is where characteristic zero enters: over `𝔽₂`, `F2 a a` is killed by `mapDomain (+)`
(`[2a] - 2[a] + [0] = 0`) without being a relation.
-/

open Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two

/-! ### The elements and submodules -/

section Defs

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V]

variable (R) in
/-- `F2 a b = [(a, b)] - [(a, 0)] - [(0, b)] + [(0, 0)]`. -/
def F2 (a b : V) : V × V →₀ R :=
  single (a, b) 1 - single (a, 0) 1 - single (0, b) 1 + single (0, 0) 1

variable (R) in
/-- The symmetry relation `F2 a b - F2 b a`. -/
def sig (a b : V) : V × V →₀ R := F2 R a b - F2 R b a

variable (R) in
/-- The cocycle relation `F2 a b + F2 (a + b) c - F2 a (b + c) - F2 b c`. -/
def kap (a b c : V) : V × V →₀ R :=
  F2 R a b + F2 R (a + b) c - F2 R a (b + c) - F2 R b c

/-- Forget the first coordinate. -/
def zero1 (p : V × V) : V × V := (0, p.2)

/-- Forget the second coordinate. -/
def zero2 (p : V × V) : V × V := (p.1, 0)

variable (R V) in
/-- The cross term: the joint kernel of the two coordinate-forgetting pushforwards. -/
def crossSub : Submodule R (V × V →₀ R) :=
  LinearMap.ker (lmapDomain R R (zero1 (V := V))) ⊓ LinearMap.ker (lmapDomain R R (zero2 (V := V)))

variable (R V) in
/-- The relations. -/
def relSub : Submodule R (V × V →₀ R) :=
  Submodule.span R (Set.range (fun p : V × V => sig R p.1 p.2) ∪
    Set.range (fun p : V × V × V => kap R p.1 p.2.1 p.2.2))

lemma mem_crossSub {w : V × V →₀ R} :
    w ∈ crossSub R V ↔ mapDomain zero1 w = 0 ∧ mapDomain zero2 w = 0 := by
  simp [crossSub, Submodule.mem_inf, LinearMap.mem_ker]

lemma F2_zero_left (b : V) : F2 R (0 : V) b = 0 := by
  simp [F2]

lemma F2_zero_right (a : V) : F2 R a (0 : V) = 0 := by
  simp [F2]

lemma mapDomain_zero1_F2 (a b : V) : mapDomain zero1 (F2 R a b) = 0 := by
  simp [F2, zero1, mapDomain_add, mapDomain_sub, mapDomain_single]

lemma mapDomain_zero2_F2 (a b : V) : mapDomain zero2 (F2 R a b) = 0 := by
  simp [F2, zero2, mapDomain_add, mapDomain_sub, mapDomain_single]

lemma F2_mem_crossSub (a b : V) : F2 R a b ∈ crossSub R V :=
  mem_crossSub.2 ⟨mapDomain_zero1_F2 a b, mapDomain_zero2_F2 a b⟩

lemma sig_mem_relSub (a b : V) : sig R a b ∈ relSub R V :=
  Submodule.subset_span (Or.inl ⟨(a, b), rfl⟩)

lemma kap_mem_relSub (a b c : V) : kap R a b c ∈ relSub R V :=
  Submodule.subset_span (Or.inr ⟨(a, b, c), rfl⟩)

/-- `mapDomain (+)`. -/
def addPush (w : V × V →₀ R) : V →₀ R := mapDomain (fun p : V × V => p.1 + p.2) w

lemma addPush_F2 (a b : V) :
    addPush (F2 R a b) = single (a + b) 1 - single a 1 - single b 1 + single 0 1 := by
  simp [addPush, F2, mapDomain_add, mapDomain_sub, mapDomain_single]

end Defs

/-! ### The twisted extension -/

section Twist

variable {Q V : Type*} [AddCommGroup Q] [AddCommGroup V]

/-- A normalized symmetric `2`-cocycle. -/
structure Cocycle (e : V → V → Q) : Prop where
  zero_left : ∀ b, e 0 b = 0
  symm : ∀ a b, e a b = e b a
  cocycle : ∀ a b c, e a b + e (a + b) c = e a (b + c) + e b c

/-- The twisted product `Q ×_e V`. -/
structure Twist (e : V → V → Q) where
  /-- The `Q` coordinate. -/
  q : Q
  /-- The `V` coordinate. -/
  v : V

namespace Twist

variable {e : V → V → Q}

omit [AddCommGroup Q] [AddCommGroup V] in
@[ext] lemma ext' {x y : Twist e} (h1 : x.q = y.q) (h2 : x.v = y.v) : x = y := by
  cases x; cases y; simp_all

lemma zero_right (he : Cocycle e) (a : V) : e a 0 = 0 := by rw [he.symm]; exact he.zero_left a

instance : Zero (Twist e) := ⟨⟨0, 0⟩⟩

/-- The twisted addition `(q, a) + (q', b) = (q + q' + e a b, a + b)`. -/
instance : Add (Twist e) := ⟨fun x y => ⟨x.q + y.q + e x.v y.v, x.v + y.v⟩⟩

instance : Neg (Twist e) := ⟨fun x => ⟨-x.q - e x.v (-x.v), -x.v⟩⟩

/-- The twisted group structure. -/
@[instance_reducible]
def addCommGroup (he : Cocycle e) : AddCommGroup (Twist e) where
  add_assoc x y z := by
    refine ext' ?_ (add_assoc _ _ _)
    change x.q + y.q + e x.v y.v + z.q + e (x.v + y.v) z.v =
      x.q + (y.q + z.q + e y.v z.v) + e x.v (y.v + z.v)
    calc _ = x.q + y.q + z.q + (e x.v y.v + e (x.v + y.v) z.v) := by abel
      _ = _ := by rw [he.cocycle]; abel
  zero_add x := by
    refine ext' ?_ (zero_add _)
    change 0 + x.q + e 0 x.v = x.q
    rw [he.zero_left, zero_add, add_zero]
  add_zero x := by
    refine ext' ?_ (add_zero _)
    change x.q + 0 + e x.v 0 = x.q
    rw [zero_right he, add_zero, add_zero]
  add_comm x y := by
    refine ext' ?_ (add_comm _ _)
    change x.q + y.q + e x.v y.v = y.q + x.q + e y.v x.v
    rw [he.symm, add_comm x.q]
  neg_add_cancel x := by
    refine ext' ?_ (neg_add_cancel _)
    change -x.q - e x.v (-x.v) + x.q + e (-x.v) x.v = 0
    rw [he.symm (-x.v)]
    abel
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

end Twist

/-- **Symmetric cocycles with divisible values are coboundaries.** -/
theorem exists_coboundary [DivisibleBy Q ℤ] {e : V → V → Q} (he : Cocycle e) :
    ∃ g : V → Q, g 0 = 0 ∧ ∀ a b, e a b = g a + g b - g (a + b) := by
  let _ := Twist.addCommGroup he
  let ι : Q →+ Twist e :=
    { toFun := fun q => ⟨q, 0⟩
      map_zero' := rfl
      map_add' := fun q q' => Twist.ext' (by
        change q + q' = q + q' + e 0 0
        rw [he.zero_left, add_zero]) (add_zero 0).symm }
  have hι : Function.Injective ι := fun q q' h => congrArg Twist.q h
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible Q).extension_property_addMonoidHom ι hι
    (AddMonoidHom.id Q)
  have hr' : ∀ q, r ⟨q, 0⟩ = q := fun q => DFunLike.congr_fun hr q
  refine ⟨fun v => r ⟨0, v⟩, ?_, fun a b => ?_⟩
  · exact hr' 0
  · have hsum : (⟨0, a⟩ : Twist e) + ⟨0, b⟩ = ⟨e a b, 0⟩ + ⟨0, a + b⟩ := by
      refine Twist.ext' ?_ ?_
      · change 0 + 0 + e a b = e a b + 0 + e 0 (a + b)
        rw [he.zero_left]; abel
      · change a + b = 0 + (a + b)
        rw [zero_add]
    have := congrArg r hsum
    rw [map_add, map_add, hr'] at this
    rw [this]; abel

end Twist

/-! ### The presentation -/

section Presentation

variable {R : Type*} [Field R] [CharZero R] {V : Type*} [AddCommGroup V]

/-- A module over a field of characteristic zero is a divisible group. -/
@[instance_reducible]
def divisibleByInt (Q : Type*) [AddCommGroup Q] [Module R Q] : DivisibleBy Q ℤ where
  div q n := ((n : R)⁻¹) • q
  div_zero q := by simp
  div_cancel {n} q hn := by
    rw [← Int.cast_smul_eq_zsmul R, smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.2 hn), one_smul]

/-- **The kernel of `mapDomain (+)` on the cross term is generated by the symmetry and cocycle
relations** (characteristic zero). -/
theorem mem_relSub_of_addPush_eq_zero {w : V × V →₀ R} (hw : w ∈ crossSub R V)
    (h : addPush w = 0) : w ∈ relSub R V := by
  set S := relSub R V
  set e : V → V → (V × V →₀ R) ⧸ S := fun a b => S.mkQ (F2 R a b) with he_def
  have hmk0 : ∀ x ∈ S, S.mkQ x = 0 := fun x hx => (Submodule.Quotient.mk_eq_zero S).2 hx
  have hcoc : Cocycle e := by
    refine ⟨fun b => by simp [he_def, F2_zero_left], fun a b => ?_, fun a b c => ?_⟩
    · have := hmk0 _ (sig_mem_relSub (R := R) a b)
      simp only [sig, map_sub] at this
      exact sub_eq_zero.1 this
    · have := hmk0 _ (kap_mem_relSub (R := R) a b c)
      simp only [kap, map_sub, map_add] at this
      simp only [he_def]
      rw [← sub_eq_zero, ← this]; abel
  let _ := divisibleByInt (R := R) ((V × V →₀ R) ⧸ S)
  obtain ⟨g, hg0, hg⟩ := exists_coboundary hcoc
  let ψ : (V →₀ R) →ₗ[R] (V × V →₀ R) ⧸ S := Finsupp.linearCombination R g
  -- the linear identity, checked on basis vectors
  let L : (V × V →₀ R) →ₗ[R] (V × V →₀ R) ⧸ S :=
    S.mkQ + ψ ∘ₗ lmapDomain R R (fun p : V × V => p.1 + p.2)
      - S.mkQ ∘ₗ lmapDomain R R zero2 - S.mkQ ∘ₗ lmapDomain R R zero1
      + (LinearMap.toSpanSingleton R _ (S.mkQ (single (0, 0) 1))) ∘ₗ
          Finsupp.linearCombination R (fun _ => (1 : R))
      - ψ ∘ₗ lmapDomain R R Prod.fst - ψ ∘ₗ lmapDomain R R Prod.snd
  have hL : L = 0 := by
    refine Finsupp.lhom_ext fun p c => ?_
    rw [← smul_single_one, map_smul, LinearMap.zero_apply]
    convert smul_zero c using 2
    obtain ⟨a, b⟩ := p
    have hF := hg a b
    simp only [he_def, F2, map_add, map_sub] at hF
    simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      lmapDomain_apply, mapDomain_single, Submodule.mkQ_apply, LinearMap.toSpanSingleton_apply,
      linearCombination_single, ψ, zero1, zero2, smul_eq_mul, mul_one]
    simp only [Submodule.mkQ_apply, one_smul] at hF ⊢
    rw [← sub_eq_zero] at hF
    rw [← hF]
    abel
  have hw' := mem_crossSub.1 hw
  have haug : Finsupp.linearCombination R (fun _ => (1 : R)) w = 0 := by
    have e1 : Finsupp.linearCombination R (fun _ : V × V => (1 : R)) w =
        Finsupp.linearCombination R (fun _ : V × V => (1 : R)) (mapDomain zero1 (mapDomain zero2 w)) := by
      rw [linearCombination_mapDomain, linearCombination_mapDomain]; rfl
    rw [e1, hw'.2, mapDomain_zero, map_zero]
  have hfst : mapDomain Prod.fst w = 0 := by
    have : (Prod.fst : V × V → V) = Prod.fst ∘ zero2 := rfl
    rw [this, mapDomain_comp, hw'.2, mapDomain_zero]
  have hsnd : mapDomain Prod.snd w = 0 := by
    have : (Prod.snd : V × V → V) = Prod.snd ∘ zero1 := rfl
    rw [this, mapDomain_comp, hw'.1, mapDomain_zero]
  have := congrArg (fun φ => φ w) hL
  simp only [L, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    lmapDomain_apply, LinearMap.zero_apply] at this
  rw [show mapDomain (fun p : V × V => p.1 + p.2) w = addPush w from rfl, h, hw'.1, hw'.2, haug,
    hfst, hsnd] at this
  simp only [map_zero, sub_zero, add_zero] at this
  exact (Submodule.Quotient.mk_eq_zero S).1 this

end Presentation

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
