module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.GrassmannianTensor
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.CoordinateReindex
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor product of classes of locally constant rank: the semiring `VectS X`

For a compact space `X`:

* `tensP`, **`tensS`**: the pointwise tensor product of maps `X → MS = Σ n, G∞(n)` (continuous on rank pieces, as for
  `sumS`), compatible with homotopy (`tensS_homotopic`);
* coordinate bijections of `ℕ` (`swapInj`, `assocInj`, `unitInj`, `distInj`) identifying the two sides of each law
  as conjugates, so that `homotopic_of_conj` gives the laws up to homotopy;
* **`instCommSemiringVectS`**: `VectS X` is a commutative semiring, with unit the trivial line `[ℂ]` and
  the sum as addition;
* `rankS_mul`: the rank is multiplicative.
-/

noncomputable section

open Matrix Function Topology StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-- The tensor product on the classifying space of all ranks. -/
def tensP (u v : MS) : MS := ⟨u.1 * v.1, tensG u.2 v.2⟩

/-- **The pointwise tensor product of two maps from a compact space to `MS` is continuous.** -/
theorem continuous_tensP_comp {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f g : C(Y, MS)) :
    Continuous fun y => tensP (f y) (g y) := by
  rw [continuous_iff_continuousAt]
  intro y
  let U : Set Y := {z | (f z).1 = (f y).1 ∧ (g z).1 = (g y).1}
  have hUo : IsOpen U := ((isOpen_discrete {(f y).1}).preimage (continuous_rankMS f)).inter
    ((isOpen_discrete {(g y).1}).preimage (continuous_rankMS g))
  have hUc : IsClosed U := ((isClosed_discrete {(f y).1}).preimage (continuous_rankMS f)).inter
    ((isClosed_discrete {(g y).1}).preimage (continuous_rankMS g))
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  let fa := rankPart f (f y).1 U fun z hz => hz.1
  let gb := rankPart g (g y).1 U fun z hz => hz.2
  have hrest : ∀ z : U, tensP (f z) (g z) = ⟨(f y).1 * (g y).1, tensG (fa z) (gb z)⟩ := fun z =>
    (congrArg₂ tensP (rankPart_spec f _ U (fun z hz => hz.1) z) (rankPart_spec g _ U (fun z hz => hz.2) z)).trans rfl
  have hc : ContinuousOn (fun y => tensP (f y) (g y)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_sigmaMk.comp (continuous_tensG_compact fa gb)).congr fun z => (hrest z).symm
  exact hc.continuousAt (hUo.mem_nhds ⟨rfl, rfl⟩)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The pointwise tensor product of maps to `MS`.** -/
def tensS (f g : C(X, MS)) : C(X, MS) := ⟨fun x => tensP (f x) (g x), continuous_tensP_comp f g⟩

theorem tensS_homotopic {f f' g g' : C(X, MS)} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (tensS f g).Homotopic (tensS f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨⟨⟨fun p => tensP (F p) (G p), continuous_tensP_comp F.toContinuousMap G.toContinuousMap⟩,
    fun x => by
      change tensP (F (0, x)) (G (0, x)) = tensP (f x) (g x)
      rw [F.apply_zero, G.apply_zero],
    fun x => by
      change tensP (F (1, x)) (G (1, x)) = tensP (f' x) (g' x)
      rw [F.apply_one, G.apply_one]⟩⟩

instance : Mul (VectS X) := ⟨Quotient.map₂ tensS fun _ _ hf _ _ hg => tensS_homotopic hf hg⟩

instance : One (VectS X) := ⟨vlineS⟩

theorem vmulS_mk (f g : C(X, MS)) : (⟦f⟧ : VectS X) * ⟦g⟧ = ⟦tensS f g⟧ := rfl

/-! ### The coordinate bijections -/

theorem unpair_left_lt {N a : ℕ} (h : a < N) : (Nat.unpair a).1 < N := lt_of_le_of_lt (Nat.unpair_left_le a) h

theorem unpair_right_lt {N a : ℕ} (h : a < N) : (Nat.unpair a).2 < N := lt_of_le_of_lt (Nat.unpair_right_le a) h

/-- The swap of the two tensor factors. -/
def swC (a : ℕ) : ℕ := Nat.pair (Nat.unpair a).2 (Nat.unpair a).1

theorem swC_swC (a : ℕ) : swC (swC a) = a := by simp [swC, Nat.unpair_pair, Nat.pair_unpair]

/-- The commutativity bijection. -/
def swapInj : CoordInj where
  σ := swC
  σinv := swC
  R _ := true
  hR i := ⟨fun _ => ⟨swC i, swC_swC i⟩, fun _ => rfl⟩
  hinv := swC_swC
  S N := N * N
  hS _ _ h := pair_lt_sq (unpair_right_lt h) (unpair_left_lt h)

/-- The associativity bijection `pair x (pair y t) ↦ pair (pair x y) t` (inverse direction). -/
def asT (i : ℕ) : ℕ :=
  Nat.pair (Nat.pair (Nat.unpair i).1 (Nat.unpair (Nat.unpair i).2).1) (Nat.unpair (Nat.unpair i).2).2

def asS (m : ℕ) : ℕ :=
  Nat.pair (Nat.unpair (Nat.unpair m).1).1 (Nat.pair (Nat.unpair (Nat.unpair m).1).2 (Nat.unpair m).2)

theorem asT_asS (m : ℕ) : asT (asS m) = m := by simp [asT, asS, Nat.unpair_pair, Nat.pair_unpair]

theorem asS_asT (i : ℕ) : asS (asT i) = i := by simp [asT, asS, Nat.unpair_pair, Nat.pair_unpair]

def assocInj : CoordInj where
  σ := asS
  σinv := asT
  R _ := true
  hR i := ⟨fun _ => ⟨asT i, asS_asT i⟩, fun _ => rfl⟩
  hinv := asT_asS
  S N := N * N * (N * N)
  hS N a h := by
    have h1 := unpair_left_lt h
    have hN : N ≤ N * N := Nat.le_mul_self N
    exact pair_lt_sq (lt_of_lt_of_le (unpair_left_lt h1) hN)
      (pair_lt_sq (unpair_right_lt h1) (unpair_right_lt h))

/-- The unit embedding `a ↦ pair 0 a`. -/
def unitInj : CoordInj where
  σ a := Nat.pair 0 a
  σinv i := (Nat.unpair i).2
  R i := decide ((Nat.unpair i).1 = 0)
  hR i := by
    constructor
    · intro h
      refine ⟨(Nat.unpair i).2, ?_⟩
      have h0 : (Nat.unpair i).1 = 0 := of_decide_eq_true h
      rw [← h0, Nat.pair_unpair]
    · rintro ⟨a, rfl⟩; simp [Nat.unpair_pair]
  hinv a := by simp [Nat.unpair_pair]
  S N := N * N
  hS N a h := pair_lt_sq (by omega) h

/-- The distributivity bijection: `τ i = pair (2·x + i % 2) y` for `(x, y) = unpair (i / 2)`. -/
def dsT (i : ℕ) : ℕ := Nat.pair (2 * (Nat.unpair (i / 2)).1 + i % 2) (Nat.unpair (i / 2)).2

def dsS (m : ℕ) : ℕ := 2 * Nat.pair ((Nat.unpair m).1 / 2) (Nat.unpair m).2 + (Nat.unpair m).1 % 2

theorem dsT_dsS (m : ℕ) : dsT (dsS m) = m := by
  unfold dsT dsS
  rw [show (2 * Nat.pair ((Nat.unpair m).1 / 2) (Nat.unpair m).2 + (Nat.unpair m).1 % 2) / 2 =
      Nat.pair ((Nat.unpair m).1 / 2) (Nat.unpair m).2 by omega,
    show (2 * Nat.pair ((Nat.unpair m).1 / 2) (Nat.unpair m).2 + (Nat.unpair m).1 % 2) % 2 = (Nat.unpair m).1 % 2
      by omega, Nat.unpair_pair]
  simp only
  rw [show 2 * ((Nat.unpair m).1 / 2) + (Nat.unpair m).1 % 2 = (Nat.unpair m).1 by omega, Nat.pair_unpair]

theorem dsS_dsT (i : ℕ) : dsS (dsT i) = i := by
  unfold dsT dsS
  rw [Nat.unpair_pair]
  simp only
  rw [show (2 * (Nat.unpair (i / 2)).1 + i % 2) / 2 = (Nat.unpair (i / 2)).1 by omega,
    show (2 * (Nat.unpair (i / 2)).1 + i % 2) % 2 = i % 2 by omega, Nat.pair_unpair]
  omega

def distInj : CoordInj where
  σ := dsS
  σinv := dsT
  R _ := true
  hR i := ⟨fun _ => ⟨dsT i, dsS_dsT i⟩, fun _ => rfl⟩
  hinv := dsT_dsS
  S N := 2 * (N * N) + 2
  hS N a h := by
    have := pair_lt_sq (K := N) (show (Nat.unpair a).1 / 2 < N by have := unpair_left_lt h; omega)
      (unpair_right_lt h)
    unfold dsS; omega

/-! ### The semiring laws -/

theorem trivPlane_one_val' (i j : ℕ) : lineG.1 i j = if i = 0 ∧ j = 0 then 1 else 0 := trivPlane_one_val i j

theorem vmulS_comm (u v : VectS X) : u * v = v * u := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  refine Quotient.sound (homotopic_of_conj swapInj (tensS f g) (tensS g f) (fun x => Nat.mul_comm _ _)
    fun x => ?_)
  funext i j
  change tensZ (g x).2.1 (f x).2.1 i j = swapInj.conjZ (tensZ (f x).2.1 (g x).2.1) i j
  simp [CoordInj.conjZ, swapInj, tensZ, swC, Nat.unpair_pair, mul_comm]

theorem vmulS_assoc (u v w : VectS X) : u * v * w = u * (v * w) := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  induction w using Quotient.inductionOn with | h h => ?_
  refine Quotient.sound (homotopic_of_conj assocInj (tensS (tensS f g) h) (tensS f (tensS g h))
    (fun x => (Nat.mul_assoc _ _ _).symm) fun x => ?_)
  funext i j
  change tensZ (f x).2.1 (tensZ (g x).2.1 (h x).2.1) i j =
    assocInj.conjZ (tensZ (tensZ (f x).2.1 (g x).2.1) (h x).2.1) i j
  simp [CoordInj.conjZ, assocInj, tensZ, asT, Nat.unpair_pair, mul_assoc]

theorem vone_mulS (u : VectS X) : 1 * u = u := by
  induction u using Quotient.inductionOn with | h f => ?_
  refine Quotient.sound (homotopic_of_conj unitInj f (tensS lineS f) (fun x => Nat.one_mul _)
    fun x => ?_).symm
  funext i j
  change tensZ lineG.1 (f x).2.1 i j = unitInj.conjZ (f x).2.1 i j
  simp only [tensZ, trivPlane_one_val', CoordInj.conjZ, unitInj, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem vzero_mulS (u : VectS X) : 0 * u = 0 := by
  induction u using Quotient.inductionOn with | h f => ?_
  refine congrArg (Quotient.mk _) (ContinuousMap.ext fun x => ?_)
  change tensP ⟨0, zeroG⟩ (f x) = ⟨0, zeroG⟩
  refine sig_val_eq (Nat.zero_mul _) ?_
  funext i j
  change tensZ zeroG.1 (f x).2.1 i j = zeroG.1 i j
  simp [tensZ, zeroG_val]

theorem vadd_mulS (u v w : VectS X) : (u + v) * w = u * w + v * w := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  induction w using Quotient.inductionOn with | h h => ?_
  refine Quotient.sound (homotopic_of_conj distInj (tensS (sumS f g) h) (sumS (tensS f h) (tensS g h))
    (fun x => (Nat.add_mul _ _ _).symm) fun x => ?_)
  funext i j
  change ilGfun (tensZ (f x).2.1 (h x).2.1) (tensZ (g x).2.1 (h x).2.1) i j =
    distInj.conjZ (tensZ (ilGfun (f x).2.1 (g x).2.1) (h x).2.1) i j
  simp only [CoordInj.conjZ, distInj, Bool.and_self, and_self, ↓reduceIte, tensZ, dsT, Nat.unpair_pair, ilGfun]
  rw [show (2 * (Nat.unpair (i / 2)).1 + i % 2) / 2 = (Nat.unpair (i / 2)).1 by omega,
    show (2 * (Nat.unpair (j / 2)).1 + j % 2) / 2 = (Nat.unpair (j / 2)).1 by omega]
  by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
  · simp [hi, hj]
  · simp [hi, hj, show (2 * (Nat.unpair (j / 2)).1 + j % 2) % 2 = 1 by omega]
  · simp [hi, hj, show (2 * (Nat.unpair (i / 2)).1 + i % 2) % 2 = 1 by omega]
  · simp [hi, hj, show (2 * (Nat.unpair (i / 2)).1 + i % 2) % 2 = 1 by omega,
      show (2 * (Nat.unpair (j / 2)).1 + j % 2) % 2 = 1 by omega]

/-- **The commutative semiring of classes of locally constant rank.** -/
instance instCommSemiringVectS : CommSemiring (VectS X) where
  mul_assoc := vmulS_assoc
  one_mul := vone_mulS
  mul_one u := (vmulS_comm u 1).trans (vone_mulS u)
  zero_mul := vzero_mulS
  mul_zero u := (vmulS_comm u 0).trans (vzero_mulS u)
  left_distrib u v w := by rw [vmulS_comm u (v + w), vadd_mulS, vmulS_comm v u, vmulS_comm w u]
  right_distrib := vadd_mulS
  mul_comm := vmulS_comm
  npow := npowRec

/-- **The rank is multiplicative.** -/
theorem rankS_mul (u v : VectS X) (x : X) : rankS (u * v) x = rankS u x * rankS v x := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  rfl

theorem rankS_one (x : X) : rankS (1 : VectS X) x = 1 := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
