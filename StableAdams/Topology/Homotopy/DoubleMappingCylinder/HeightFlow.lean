module

public import StableAdams.Topology.Homotopy.DoubleMappingCylinder.Collapse
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.DoubleMappingCylinder.PushoutLegEmbedding
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Height and flows on the double mapping cylinder

For `M = dcyl a` (`X ∪_{A×0} (A × I) ∪_{A×1} B`, `A` closed in `B`):

* `ht : M → I` (`0` on `X`, `s` on `[u, s]`, `1` on `B`);
* `flow φ : M × I → M`, `[u, s] ↦ [u, φ(t, s)]`, fixing `X` and `B`, for `φ(t, 0) = 0`,
  `φ(t, 1) = 1`; the downward and upward flows `downφ`, `upφ`;
* `ιX` and `ιB` are closed embeddings (`isClosedEmbedding_ιX`, `isClosedEmbedding_ιB`).
-/

noncomputable section

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels Topology

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {X B : Type u} [TopologicalSpace X] [TopologicalSpace B] {A : Set B} (a : C(A, X))

/-- The height on `N`. -/
def htN : C(cylN a, I) :=
  ⟨Pushout.desc (fun p : A × I => p.2) (fun _ => 0) fun p => p.2,
    Pushout.continuous_of continuous_snd continuous_const⟩

/-- **The height** on the double mapping cylinder. -/
def ht : C(dcyl a, I) :=
  ⟨Pushout.desc (fun _ => 1) (htN a) fun _ => rfl,
    Pushout.continuous_of continuous_const (htN a).continuous⟩

@[simp] theorem ht_ιX (x : X) : ht a (ιX a x) = 0 := rfl
@[simp] theorem ht_cyl (p : A × I) : ht a (cyl a p) = p.2 := rfl
@[simp] theorem ht_ιB (b : B) : ht a (ιB a b) = 1 := rfl

/-- Induction over the points of the double mapping cylinder. -/
theorem dcyl_ind {P : dcyl a → Prop} (hX : ∀ x, P (ιX a x)) (hC : ∀ p, P (cyl a p))
    (hB : ∀ b, P (ιB a b)) : ∀ q, P q := by
  intro q
  induction q using Pushout.ind with
  | hB b => exact hB b
  | hX n =>
    induction n using Pushout.ind with
    | hB p => exact hC p
    | hX x => exact hX x

/-- Admissible flow functions. -/
structure FlowFun where
  φ : C(I × I, I)
  zero : ∀ t, φ (t, 0) = 0
  one : ∀ t, φ (t, 1) = 1
  start : ∀ s, φ (0, s) = s

variable {a}

/-- The flow on points. -/
def flowFun (F : FlowFun) (q : dcyl a × I) : dcyl a :=
  Pushout.desc (ιB a)
    (Pushout.desc (fun p : A × I => cyl a (p.1, F.φ (q.2, p.2))) (ιX a) fun p => by
      obtain ⟨⟨x, s⟩, hs⟩ := p
      change s = 0 at hs
      subst hs
      change cyl a (x, F.φ (q.2, 0)) = ιX a (a x)
      rw [F.zero, cyl_zero])
    (fun x => by
      change ιB a x = cyl a (x, F.φ (q.2, 1))
      rw [F.one, cyl_one]) q.1

theorem continuous_flowFun (F : FlowFun) : Continuous (flowFun (a := a) F) := by
  refine Pushout.continuous_prod_of ((ιB a).continuous.comp continuous_fst) ?_
  refine Pushout.continuous_prod_of ?_ ((ιX a).continuous.comp continuous_fst)
  exact (cyl a).continuous.comp ((continuous_fst.comp continuous_fst).prodMk
    (F.φ.continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

@[simp] theorem flowFun_ιX (F : FlowFun) (x : X) (t : I) : flowFun F (ιX a x, t) = ιX a x := rfl
@[simp] theorem flowFun_ιB (F : FlowFun) (b : B) (t : I) : flowFun F (ιB a b, t) = ιB a b := rfl
@[simp] theorem flowFun_cyl (F : FlowFun) (p : A × I) (t : I) :
    flowFun F (cyl a p, t) = cyl a (p.1, F.φ (t, p.2)) := rfl

theorem flowFun_zero (F : FlowFun) (q : dcyl a) : flowFun F (q, 0) = q := by
  induction q using dcyl_ind with
  | hX x => rfl
  | hC p => rw [flowFun_cyl, F.start]
  | hB b => rfl

theorem ht_flowFun (F : FlowFun) (q : dcyl a) (t : I) :
    ht a (flowFun F (q, t)) = F.φ (t, ht a q) := by
  induction q using dcyl_ind with
  | hX x => rw [flowFun_ιX, ht_ιX, F.zero]
  | hC p => rw [flowFun_cyl, ht_cyl, ht_cyl]
  | hB b => rw [flowFun_ιB, ht_ιB, F.one]

/-- The downward flow `s - t min(s, 2(1-s))`. -/
def downφ : FlowFun where
  φ := ⟨fun p => ⟨p.2 - p.1 * min (p.2 : ℝ) (2 * (1 - p.2)), by
      have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
      have h1 : min (p.2 : ℝ) (2 * (1 - p.2)) ≤ p.2 := min_le_left _ _
      have h2 : 0 ≤ min (p.2 : ℝ) (2 * (1 - p.2)) := le_min (by linarith) (by linarith)
      nlinarith, by
      have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
      have h2 : 0 ≤ min (p.2 : ℝ) (2 * (1 - p.2)) := le_min (by assumption) (by linarith)
      nlinarith⟩, by fun_prop⟩
  zero t := by apply Subtype.ext; simp
  one t := by apply Subtype.ext; simp
  start s := by apply Subtype.ext; simp

/-- The upward flow `s + t min(1-s, 2s)`. -/
def upφ : FlowFun where
  φ := ⟨fun p => ⟨p.2 + p.1 * min (1 - (p.2 : ℝ)) (2 * p.2), by
      have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
      have h2 : 0 ≤ min (1 - (p.2 : ℝ)) (2 * p.2) := le_min (by linarith) (by linarith)
      nlinarith, by
      have := p.1.2.1; have := p.1.2.2; have := p.2.2.1; have := p.2.2.2
      have h1 : min (1 - (p.2 : ℝ)) (2 * p.2) ≤ 1 - p.2 := min_le_left _ _
      have h2 : 0 ≤ min (1 - (p.2 : ℝ)) (2 * p.2) := le_min (by linarith) (by linarith)
      nlinarith⟩, by fun_prop⟩
  zero t := by apply Subtype.ext; simp
  one t := by apply Subtype.ext; simp
  start s := by apply Subtype.ext; simp

theorem downφ_le (t s : I) : (downφ.φ (t, s) : ℝ) ≤ s := by
  change (s : ℝ) - t * min (s : ℝ) (2 * (1 - s)) ≤ s
  have := t.2.1; have := s.2.1; have := s.2.2
  have h2 : 0 ≤ min (s : ℝ) (2 * (1 - s)) := le_min (by assumption) (by linarith)
  nlinarith

theorem le_upφ (t s : I) : (s : ℝ) ≤ upφ.φ (t, s) := by
  change (s : ℝ) ≤ s + t * min (1 - (s : ℝ)) (2 * s)
  have := t.2.1; have := s.2.1; have := s.2.2
  have h2 : 0 ≤ min (1 - (s : ℝ)) (2 * s) := le_min (by linarith) (by linarith)
  nlinarith

theorem downφ_one {s : I} (hs : (s : ℝ) ≤ 2 / 3) : downφ.φ (1, s) = 0 := by
  apply Subtype.ext
  change (s : ℝ) - ((1 : I) : ℝ) * min (s : ℝ) (2 * (1 - s)) = 0
  rw [min_eq_left (by linarith)]
  simp

theorem upφ_one {s : I} (hs : 1 / 3 ≤ (s : ℝ)) : upφ.φ (1, s) = 1 := by
  apply Subtype.ext
  change (s : ℝ) + ((1 : I) : ℝ) * min (1 - (s : ℝ)) (2 * s) = 1
  rw [min_eq_left (by linarith)]
  simp

/-! ### Embeddings -/

variable (a)

theorem isClosedEmbedding_ιX (hA : IsClosed A) : IsClosedEmbedding (ιX a) :=
  (Pushout.isClosedEmbedding_inX hA).comp
    (Pushout.isClosedEmbedding_inX (isClosed_eq continuous_snd continuous_const))

theorem isClosedEmbedding_a1 : IsClosedEmbedding (a1 a) := by
  let S : Set (A × I) := {p | p.2 = 1}
  have hS : IsClosed S := isClosed_eq continuous_snd continuous_const
  have hSd : Disjoint S (bot (A := A)) := Set.disjoint_left.2 fun p h1 h0 => by
    change p.2 = 1 at h1; change p.2 = 0 at h0
    rw [h1] at h0; exact one_ne_zero h0
  have h1 := isClosedEmbedding_inB_on (f := a0 a) hS hSd
  let ι1 : A → S := fun x => ⟨(x, 1), rfl⟩
  have h2 : IsClosedEmbedding ι1 := by
    refine .of_continuous_injective_isClosedMap (by fun_prop) (fun x y h => ?_) fun C hC => ?_
    · exact congrArg Prod.fst (congrArg Subtype.val h)
    · have : ι1 '' C = Subtype.val ⁻¹' (C ×ˢ univ) := by
        ext ⟨⟨x, t⟩, ht⟩
        change t = 1 at ht
        subst ht
        simp only [mem_image, mem_preimage, mem_prod, mem_univ, and_true]
        constructor
        · rintro ⟨y, hy, hxy⟩
          have := congrArg (fun q : S => q.1.1) hxy
          simp only [ι1] at this
          rw [← this]; exact hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [this]
      exact (hC.prod isClosed_univ).preimage continuous_subtype_val
  exact h1.comp h2

theorem isClosedEmbedding_ιB (hA : IsClosed A) : IsClosedEmbedding (ιB a) :=
  isClosedEmbedding_inB hA (isClosedEmbedding_a1 a)

end StableAdams.SimplicialSpaceRealization
