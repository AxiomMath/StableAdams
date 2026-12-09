module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.FiberBundle.Join.Circle
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.FiberBundle.Join.CircleBundle
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Milnor weak join `E^M D` of a discrete group and the map `B^M θ_T : B^M G → B_T`

`E^M D` (`EM D`) is the weak realization of the join of countably many discrete copies of `D`:
its points are finitely supported `t : ℕ × D →₀ ℝ` with `t ≥ 0`, `Σ t = 1` and at most one
nonzero label at every index. Its topology is the final topology of the closed faces
`face N ℓ : Δ^N → E^M D`, `x ↦ Σ_j x_j (j, ℓ_j)`.

* `continuous_of_face`: a map out of `E^M D` is continuous iff it is continuous on every face;
  `continuous_of_coord`: a map into `E^M D` with support in a fixed finite set and continuous
  coordinates is continuous.
* the left action `g • t` relabels `(i, h) ↦ (i, g h)`; it is free, continuous, and
  `E^M D → B^M D` is a quotient covering map (`isQuotientCoveringMap_πM`)
  onto a Hausdorff base (separated by the invariants `Σ_d t_{i,d} t_{j,dc}`);
  the converted right action is `x · d = d⁻¹ • x` (`MulAction Dᵐᵒᵖ (EM D)`).
* `E^M D` is contractible.
* `Phi θ t = (Σ_g √(t_{i,g}) θ(g))_i : E^M G → E_T` is continuous and equivariant
  (`Phi θ (op g • x) = op (θ g) • Phi θ x`), and descends to `BMtheta θ : B^M G → B_T`.
-/

open Set Topology Function unitInterval

open scoped Classical

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CircleJoin

variable {D : Type u}

/-! ### Faces -/

/-- The labelled vertices `j ↦ (j, ℓ j)` of a face. -/
def faceEmb (N : ℕ) (ℓ : Fin (N + 1) → D) : Fin (N + 1) ↪ ℕ × D :=
  ⟨fun j => ((j : ℕ), ℓ j), fun _ _ h => Fin.ext (congrArg Prod.fst h)⟩

@[simp] theorem faceEmb_apply (N : ℕ) (ℓ : Fin (N + 1) → D) (j : Fin (N + 1)) :
    faceEmb N ℓ j = ((j : ℕ), ℓ j) := rfl

/-- The point `Σ_j x_j (j, ℓ_j)` of a face, as a finite-support function. -/
def faceF (N : ℕ) (ℓ : Fin (N + 1) → D) (x : Fin (N + 1) → ℝ) : (ℕ × D) →₀ ℝ :=
  Finsupp.embDomain (faceEmb N ℓ) (Finsupp.equivFunOnFinite.symm x)

theorem faceF_apply (N : ℕ) (ℓ : Fin (N + 1) → D) (x : Fin (N + 1) → ℝ) (i : ℕ) (d : D) :
    faceF N ℓ x (i, d) = if h : i < N + 1 then (if ℓ ⟨i, h⟩ = d then x ⟨i, h⟩ else 0) else 0 := by
  unfold faceF
  split_ifs with h1 h2
  · have : (i, d) = faceEmb N ℓ ⟨i, h1⟩ := by rw [faceEmb_apply, h2]
    rw [this, Finsupp.embDomain_apply_self]
    rfl
  · refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨j, hj⟩
    simp only [faceEmb_apply, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    exact h2 rfl
  · refine Finsupp.embDomain_of_notMem_range _ _ _ ?_
    rintro ⟨j, hj⟩
    simp only [faceEmb_apply, Prod.mk.injEq] at hj
    exact h1 (hj.1 ▸ j.2)

theorem faceF_sum {M : Type v} [AddCommMonoid M] (N : ℕ) (ℓ : Fin (N + 1) → D)
    (x : Fin (N + 1) → ℝ) (g : ℕ × D → ℝ → M) (hg : ∀ k, g k 0 = 0) :
    (faceF N ℓ x).sum g = ∑ j : Fin (N + 1), g ((j : ℕ), ℓ j) (x j) := by
  rw [faceF, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun j => hg _)]
  rfl

/-- A finite-support function supported on the labelled vertices of a face is a point of it. -/
theorem faceF_eq {t : (ℕ × D) →₀ ℝ} {N : ℕ} {ℓ : Fin (N + 1) → D}
    (h : ∀ i d, t (i, d) ≠ 0 → ∃ hi : i < N + 1, ℓ ⟨i, hi⟩ = d) :
    faceF N ℓ (fun j => t ((j : ℕ), ℓ j)) = t := by
  ext ⟨i, d⟩
  rw [faceF_apply]
  split_ifs with h1 h2
  · rw [h2]
  · by_contra hne
    obtain ⟨_, h3⟩ := h _ _ (Ne.symm hne)
    exact h2 h3
  · by_contra hne
    obtain ⟨h3, _⟩ := h _ _ (Ne.symm hne)
    exact h1 h3

/-! ### The weak join `E^M D` -/

variable (D) in
/-- `E^M D`: finitely supported weights `t_{i,d} ≥ 0` of total sum one with at most one nonzero
label at every index. -/
def EM : Type u :=
  {t : (ℕ × D) →₀ ℝ // (∀ k, 0 ≤ t k) ∧ t.sum (fun _ a => a) = 1 ∧
    ∀ i d d', t (i, d) ≠ 0 → t (i, d') ≠ 0 → d = d'}

theorem faceF_mem (N : ℕ) (ℓ : Fin (N + 1) → D) (x : stdSimplex ℝ (Fin (N + 1))) :
    (∀ k, 0 ≤ faceF N ℓ x.1 k) ∧ (faceF N ℓ x.1).sum (fun _ a => a) = 1 ∧
      ∀ i d d', faceF N ℓ x.1 (i, d) ≠ 0 → faceF N ℓ x.1 (i, d') ≠ 0 → d = d' := by
  refine ⟨fun ⟨i, d⟩ => ?_, ?_, fun i d d' h h' => ?_⟩
  · rw [faceF_apply]
    split_ifs
    exacts [x.2.1 _, le_rfl, le_rfl]
  · rw [faceF_sum _ _ _ _ (fun _ => rfl)]
    exact x.2.2
  · rw [faceF_apply] at h h'
    split_ifs at h h' with h1 h2 h3
    · exact h2.symm.trans h3
    all_goals exact absurd rfl ‹_›

/-- The closed face `Δ^N → E^M D` with labels `ℓ`. -/
def face (N : ℕ) (ℓ : Fin (N + 1) → D) (x : stdSimplex ℝ (Fin (N + 1))) : EM D :=
  ⟨faceF N ℓ x.1, faceF_mem N ℓ x⟩

@[simp] theorem face_val (N : ℕ) (ℓ : Fin (N + 1) → D) (x : stdSimplex ℝ (Fin (N + 1))) :
    (face N ℓ x).1 = faceF N ℓ x.1 := rfl

/-- Every point of `E^M D` lies on a face. -/
theorem exists_face [Inhabited D] (t : EM D) :
    ∃ N ℓ x, face N ℓ x = t := by
  set N := t.1.support.sup Prod.fst
  let ℓ : Fin (N + 1) → D := fun j =>
    if h : ∃ d, t.1 ((j : ℕ), d) ≠ 0 then h.choose else default
  have hsupp : ∀ i d, t.1 (i, d) ≠ 0 → ∃ hi : i < N + 1, ℓ ⟨i, hi⟩ = d := by
    intro i d hne
    have hi : i < N + 1 := Nat.lt_succ_of_le
      (Finset.le_sup (f := Prod.fst) (Finsupp.mem_support_iff.2 hne))
    refine ⟨hi, ?_⟩
    have hex : ∃ d, t.1 (i, d) ≠ 0 := ⟨d, hne⟩
    simp only [ℓ, hex, ↓reduceDIte]
    exact t.2.2.2 i _ _ hex.choose_spec hne
  have heq := faceF_eq hsupp
  have hx : (fun j : Fin (N + 1) => t.1 ((j : ℕ), ℓ j)) ∈ stdSimplex ℝ (Fin (N + 1)) := by
    refine ⟨fun j => t.2.1 _, ?_⟩
    have := t.2.2.1
    rw [← heq, faceF_sum _ _ _ _ (fun _ => rfl)] at this
    exact this
  exact ⟨N, ℓ, ⟨_, hx⟩, Subtype.ext heq⟩

/-- The final (weak) topology of the closed faces. -/
instance : TopologicalSpace (EM D) :=
  ⨆ p : Σ N, Fin (N + 1) → D, TopologicalSpace.coinduced (face p.1 p.2) inferInstance

theorem continuous_face (N : ℕ) (ℓ : Fin (N + 1) → D) : Continuous (face N ℓ) :=
  continuous_iff_coinduced_le.2
    (le_iSup (fun p : Σ N, Fin (N + 1) → D => TopologicalSpace.coinduced (face p.1 p.2) _) ⟨N, ℓ⟩)

theorem isOpen_EM_iff {U : Set (EM D)} :
    IsOpen U ↔ ∀ N (ℓ : Fin (N + 1) → D), IsOpen (face N ℓ ⁻¹' U) := by
  show IsOpen[⨆ p : Σ N, Fin (N + 1) → D, TopologicalSpace.coinduced (face p.1 p.2) _] U ↔ _
  rw [isOpen_iSup_iff]
  exact ⟨fun h N ℓ => h ⟨N, ℓ⟩, fun h p => h p.1 p.2⟩

/-- **Continuity criterion**: a map out of `E^M D` is continuous iff its restriction along every
closed face inclusion is continuous. -/
theorem continuous_of_face {Y : Type w} [TopologicalSpace Y] {f : EM D → Y}
    (h : ∀ N (ℓ : Fin (N + 1) → D), Continuous (f ∘ face N ℓ)) : Continuous f :=
  continuous_iSup_dom.2 fun p => continuous_coinduced_dom.2 (h p.1 p.2)

/-- All faces at once. -/
def sigmaFace (p : Σ q : Σ N, Fin (N + 1) → D, stdSimplex ℝ (Fin (q.1 + 1))) : EM D :=
  face p.1.1 p.1.2 p.2

theorem isQuotientMap_sigmaFace [Inhabited D] : IsQuotientMap (sigmaFace (D := D)) := by
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U => ?_, fun t => ?_⟩
  · rw [isOpen_sigma_iff, isOpen_EM_iff]
    exact ⟨fun h N ℓ => h ⟨N, ℓ⟩, fun h p => h p.1 p.2⟩
  · obtain ⟨N, ℓ, x, h⟩ := exists_face t
    exact ⟨⟨⟨N, ℓ⟩, x⟩, h⟩

/-- A map out of `Y × E^M D`, `Y` locally compact, is continuous once it is continuous on every
`Y × Δ^N`. -/
theorem continuous_of_face_prod [Inhabited D] {Y : Type v} {Z : Type w} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [TopologicalSpace Z] {f : Y × EM D → Z}
    (h : ∀ N (ℓ : Fin (N + 1) → D),
      Continuous fun p : Y × stdSimplex ℝ (Fin (N + 1)) => f (p.1, face N ℓ p.2)) :
    Continuous f := by
  refine isQuotientMap_sigmaFace.continuous_lift_prod_right ?_
  have h' : Continuous fun q : Σ q : Σ N, Fin (N + 1) → D,
      stdSimplex ℝ (Fin (q.1 + 1)) × Y => f (q.2.2, sigmaFace ⟨q.1, q.2.1⟩) :=
    continuous_sigma fun p => (h p.1 p.2).comp continuous_swap
  refine ((h'.comp (Homeomorph.sigmaProdDistrib (Y := Y)
    (X := fun q : Σ N, Fin (N + 1) → D => stdSimplex ℝ (Fin (q.1 + 1)))).continuous).comp
    continuous_swap).congr ?_
  rintro ⟨y, p, x⟩
  rfl

/-- The coordinate `t ↦ t_{i,d}` is continuous. -/
theorem continuous_coord' (k : ℕ × D) : Continuous fun t : EM D => t.1 k := by
  refine continuous_of_face fun N ℓ => ?_
  obtain ⟨i, d⟩ := k
  have : (fun t : EM D => t.1 (i, d)) ∘ face N ℓ = fun x =>
      if h : i < N + 1 then (if ℓ ⟨i, h⟩ = d then x.1 ⟨i, h⟩ else 0) else 0 := by
    funext x
    exact faceF_apply N ℓ x.1 i d
  rw [this]
  split_ifs
  exacts [(continuous_apply _).comp continuous_subtype_val, continuous_const, continuous_const]

instance : T2Space (EM D) :=
  T2Space.of_injective_continuous (f := fun t : EM D => fun k => t.1 k)
    (fun _ _ h => Subtype.ext (Finsupp.ext (congrFun h))) (continuous_pi continuous_coord')

theorem exists_ne_zero (t : EM D) : ∃ k, t.1 k ≠ 0 := by
  by_contra h
  push Not at h
  have h0 : t.1 = 0 := Finsupp.ext h
  have := t.2.2.1
  rw [h0, Finsupp.sum_zero_index] at this
  exact zero_ne_one this

/-- **Maps into `E^M D`**: a map with support in a fixed finite set and continuous coordinates is
continuous (it factors through finitely many faces, glued along closed sets). -/
theorem continuous_of_coord {Y : Type w} [TopologicalSpace Y] {f : Y → EM D}
    (S : Finset (ℕ × D)) (hS : ∀ y k, k ∉ S → (f y).1 k = 0)
    (hc : ∀ k, Continuous fun y => (f y).1 k) : Continuous f := by
  set M := S.sup Prod.fst
  set F : Finset D := S.image Prod.snd
  let C : (Fin (M + 1) → F) → Set Y := fun ℓ =>
    {y | ∀ j : Fin (M + 1), ∀ d, d ≠ (ℓ j : D) → (f y).1 ((j : ℕ), d) = 0}
  have hmemS : ∀ y k, (f y).1 k ≠ 0 → k ∈ S := fun y k hk => by
    by_contra h; exact hk (hS y k h)
  have hsupp : ∀ ℓ, ∀ y ∈ C ℓ, ∀ i d, (f y).1 (i, d) ≠ 0 →
      ∃ hi : i < M + 1, ((ℓ ⟨i, hi⟩ : F) : D) = d := by
    intro ℓ y hy i d hne
    have hi : i < M + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) (hmemS y _ hne))
    refine ⟨hi, ?_⟩
    by_contra h
    exact hne (hy ⟨i, hi⟩ d (Ne.symm h))
  refine LocallyFinite.continuous (f := C) (locallyFinite_of_finite _) ?_ ?_ ?_
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨k, hk⟩ := exists_ne_zero (f y)
    have d0 : F := ⟨k.2, Finset.mem_image_of_mem _ (hmemS y k hk)⟩
    let ℓ : Fin (M + 1) → F := fun j =>
      if h : ∃ d ∈ F, (f y).1 ((j : ℕ), d) ≠ 0 then ⟨h.choose, h.choose_spec.1⟩ else d0
    refine mem_iUnion.2 ⟨ℓ, fun j d hd => ?_⟩
    by_contra hne
    have hdF : d ∈ F := Finset.mem_image_of_mem Prod.snd (hmemS y _ hne)
    have hex : ∃ d ∈ F, (f y).1 ((j : ℕ), d) ≠ 0 := ⟨d, hdF, hne⟩
    apply hd
    simp only [ℓ, hex, ↓reduceDIte]
    exact (f y).2.2.2 _ _ _ hne hex.choose_spec.2
  · intro ℓ
    simp only [C, Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq (hc _) continuous_const
  · intro ℓ
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : ∀ y : C ℓ, faceF M (fun j => (ℓ j : D))
        (fun j => (f y).1 ((j : ℕ), (ℓ j : D))) = (f y).1 := fun y =>
      faceF_eq (hsupp ℓ y.1 y.2)
    have hx : ∀ y : C ℓ, (fun j : Fin (M + 1) => (f y).1 ((j : ℕ), (ℓ j : D))) ∈
        stdSimplex ℝ (Fin (M + 1)) := fun y => by
      refine ⟨fun j => (f y).2.1 _, ?_⟩
      have := (f y).2.2.1
      rw [← heq y, faceF_sum _ _ _ _ (fun _ => rfl)] at this
      exact this
    have : (C ℓ).domRestrict f = fun y => face M (fun j => (ℓ j : D)) ⟨_, hx y⟩ :=
      funext fun y => Subtype.ext (heq y).symm
    rw [this]
    refine (continuous_face _ _).comp (Continuous.subtype_mk (continuous_pi fun j => ?_) _)
    exact (hc _).comp continuous_subtype_val

/-! ### The left action, the converted right action and the base point -/

section Group

variable [Group D]

/-- A group is inhabited by `1` (a local instance, used to pick labels at empty indices). -/
@[instance_reducible] def inhabitedOfGroup : Inhabited D := ⟨1⟩

attribute [local instance] inhabitedOfGroup

/-- The distinguished point: coordinate one at `(0, 1)`, zero elsewhere. -/
def e0 : EM D :=
  ⟨Finsupp.single (0, 1) 1, by
    refine ⟨fun k => ?_, by simp [Finsupp.sum_single_index], fun i d d' h h' => ?_⟩
    · rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · rw [Finsupp.single_apply] at h h'
      split_ifs at h h' with h1 h2
      · exact (congrArg Prod.snd h1).symm.trans (congrArg Prod.snd h2)
      all_goals exact absurd rfl ‹_›⟩

/-- Relabelling `(i, h) ↦ (i, g h)` on finite-support functions. -/
def lsmulF (g : D) (t : (ℕ × D) →₀ ℝ) : (ℕ × D) →₀ ℝ :=
  Finsupp.equivMapDomain (Equiv.prodCongr (Equiv.refl ℕ) (Equiv.mulLeft g)) t

@[simp] theorem lsmulF_apply (g : D) (t : (ℕ × D) →₀ ℝ) (i : ℕ) (h : D) :
    lsmulF g t (i, h) = t (i, g⁻¹ * h) := by
  simp [lsmulF, Finsupp.equivMapDomain_apply]

theorem lsmulF_faceF (g : D) (N : ℕ) (ℓ : Fin (N + 1) → D) (x : Fin (N + 1) → ℝ) :
    lsmulF g (faceF N ℓ x) = faceF N (fun j => g * ℓ j) x := by
  ext ⟨i, h⟩
  rw [lsmulF_apply, faceF_apply, faceF_apply]
  split_ifs with h1 h2 h3 h3 <;> first | rfl | exact absurd (by rw [h2, mul_inv_cancel_left]) h3 |
    exact absurd (by rw [← h3, inv_mul_cancel_left]) h2

/-- The free left action of `D` on `E^M D`. -/
instance : MulAction D (EM D) where
  smul g t := ⟨lsmulF g t.1, by
    obtain ⟨N, ℓ, x, rfl⟩ := exists_face t
    rw [face_val, lsmulF_faceF]
    exact faceF_mem N _ x⟩
  one_smul t := Subtype.ext (by ext ⟨i, h⟩; simp [HSMul.hSMul, SMul.smul])
  mul_smul g g' t := Subtype.ext (by
    ext ⟨i, h⟩
    show lsmulF (g * g') t.1 (i, h) = lsmulF g (lsmulF g' t.1) (i, h)
    simp [mul_assoc])

theorem em_smul_val (g : D) (t : EM D) : (g • t).1 = lsmulF g t.1 := rfl

@[simp] theorem em_smul_apply (g : D) (t : EM D) (i : ℕ) (h : D) :
    (g • t).1 (i, h) = t.1 (i, g⁻¹ * h) := lsmulF_apply _ _ _ _

theorem smul_face (g : D) (N : ℕ) (ℓ : Fin (N + 1) → D) (x : stdSimplex ℝ (Fin (N + 1))) :
    g • face N ℓ x = face N (fun j => g * ℓ j) x :=
  Subtype.ext (lsmulF_faceF _ _ _ _)

/-- Each `t ↦ g • t` is continuous. -/
instance : ContinuousConstSMul D (EM D) := by
  refine ⟨fun g => continuous_of_face fun N ℓ => ?_⟩
  have : (fun t : EM D => g • t) ∘ face N ℓ = face N (fun j => g * ℓ j) :=
    funext fun x => smul_face g N ℓ x
  rw [this]
  exact continuous_face _ _

/-- For a discrete topology on `D`, the action map `D × E^M D → E^M D` is continuous. -/
theorem continuousSMul_of_discrete [TopologicalSpace D] [DiscreteTopology D] :
    ContinuousSMul D (EM D) :=
  ⟨continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g⟩

/-- The action is free. -/
theorem eq_one_of_smul_eq {g : D} {t : EM D} (h : g • t = t) : g = 1 := by
  obtain ⟨⟨i, d⟩, hk⟩ := exists_ne_zero t
  have h1 : t.1 (i, g⁻¹ * d) ≠ 0 := by
    rw [← em_smul_apply, h]; exact hk
  have := t.2.2.2 i _ _ h1 hk
  rw [inv_mul_eq_iff_eq_mul, right_eq_mul] at this
  exact this

instance : IsCancelSMul D (EM D) :=
  isCancelSMul_iff_eq_one_of_smul_eq.2 fun _ _ h => eq_one_of_smul_eq h

/-- The converted right action `x · d = d⁻¹ • x`. -/
instance : MulAction Dᵐᵒᵖ (EM D) where
  smul d x := d.unop⁻¹ • x
  one_smul x := by show (1 : D)⁻¹ • x = x; rw [inv_one, one_smul]
  mul_smul a b x := by
    show (b.unop * a.unop)⁻¹ • x = a.unop⁻¹ • b.unop⁻¹ • x
    rw [mul_inv_rev, mul_smul]

theorem op_smul_eq (d : D) (x : EM D) : MulOpposite.op d • x = d⁻¹ • x := rfl

/-! ### The orbit space `B^M D` -/

variable (D) in
/-- `B^M D = E^M D / D`, the orbit space of the left action. -/
def BM : Type u := Quotient (MulAction.orbitRel D (EM D))

instance : TopologicalSpace (BM D) := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The orbit projection `E^M D → B^M D`. -/
def πM : EM D → BM D := Quotient.mk _

theorem continuous_πM : Continuous (πM (D := D)) := continuous_quotient_mk'

theorem isQuotientMap_πM : IsQuotientMap (πM (D := D)) := isQuotientMap_quotient_mk'

theorem πM_eq_iff {s t : EM D} : πM s = πM t ↔ s ∈ MulAction.orbit D t := Quotient.eq''

theorem πM_smul (g : D) (t : EM D) : πM (g • t) = πM t := πM_eq_iff.2 ⟨g, rfl⟩

theorem πM_op_smul (g : D) (t : EM D) : πM (MulOpposite.op g • t) = πM t := πM_smul _ _

/-- The orbit projection is a quotient covering map for the free left action: the open sets
`{t : t_{i,d} > 0}` are disjoint from all their nontrivial translates. -/
theorem isQuotientCoveringMap_πM : IsQuotientCoveringMap (πM (D := D)) D where
  __ := isQuotientMap_πM
  apply_eq_iff_mem_orbit := πM_eq_iff
  disjoint t := by
    obtain ⟨⟨i, d⟩, hk⟩ := exists_ne_zero t
    refine ⟨{s : EM D | 0 < s.1 (i, d)}, (isOpen_lt continuous_const
      (continuous_coord' _)).mem_nhds (lt_of_le_of_ne (t.2.1 _) (Ne.symm hk)), ?_⟩
    rintro g ⟨_, ⟨s, hs, rfl⟩, hgs⟩
    have hgs' : s.1 (i, g⁻¹ * d) ≠ 0 := by
      have : 0 < (g • s).1 (i, d) := hgs
      rw [em_smul_apply] at this; exact this.ne'
    have := s.2.2.2 i _ _ hgs' (ne_of_gt hs)
    rw [inv_mul_eq_iff_eq_mul, right_eq_mul] at this
    exact this

variable {D' : Type v} [Group D']

end Group

/-! ### The map `Φ : E^M G → E_T` -/

section Phi

variable {G : Type u} [Group G] {G' : Type v} [Group G']

attribute [local instance] inhabitedOfGroup

/-- `Φ(t)_i = Σ_g √(t_{i,g}) θ(g)`, summed over the nonzero finite-support coordinates. -/
def PhiF (θ : G →* Circle) (t : (ℕ × G) →₀ ℝ) : ℕ →₀ ℂ :=
  t.sum fun k a => Finsupp.single k.1 ((Real.sqrt a : ℂ) * (θ k.2 : ℂ))

/-- The vector `(√x_j θ(ℓ_j))_j ∈ ℂ^{N+1}`. -/
def phiVec (θ : G →* Circle) (N : ℕ) (ℓ : Fin (N + 1) → G) (x : Fin (N + 1) → ℝ) : Space N :=
  WithLp.toLp 2 fun j => (Real.sqrt (x j) : ℂ) * (θ (ℓ j) : ℂ)

theorem PhiF_faceF (θ : G →* Circle) (N : ℕ) (ℓ : Fin (N + 1) → G) (x : Fin (N + 1) → ℝ) :
    PhiF θ (faceF N ℓ x) = extend N (phiVec θ N ℓ x) := by
  rw [PhiF, faceF_sum _ _ _ _ (fun k => by simp)]
  ext i
  rw [Finsupp.finsetSum_apply, extend_apply]
  by_cases hi : i < N + 1
  · rw [pad_of_lt _ hi, Finset.sum_eq_single (⟨i, hi⟩ : Fin (N + 1))]
    · simp [phiVec]
    · intro j _ hj
      simp [show (j : ℕ) ≠ i from fun h => hj (Fin.ext h)]
    · simp
  · rw [pad_of_le _ (by omega)]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [show (j : ℕ) ≠ i from fun h => hi (h ▸ j.2)]

theorem phiVec_eq_joinVec (θ : G →* Circle) (N : ℕ) (ℓ : Fin (N + 1) → G)
    (x : stdSimplex ℝ (Fin (N + 1))) : phiVec θ N ℓ x.1 = joinVec (x, fun j => θ (ℓ j)) := rfl

theorem sqNorm_PhiF (θ : G →* Circle) (t : EM G) : sqNorm (PhiF θ t.1) = 1 := by
  obtain ⟨N, ℓ, x, rfl⟩ := exists_face t
  rw [face_val, PhiF_faceF, sqNorm_extend, phiVec_eq_joinVec,
    mem_sphere_zero_iff_norm.1 (joinVec_mem _), one_pow]

/-- `Φ : E^M G → E_T`. -/
def Phi (θ : G →* Circle) (t : EM G) : ET := ⟨PhiF θ t.1, sqNorm_PhiF θ t⟩

theorem Phi_val (θ : G →* Circle) (t : EM G) : (Phi θ t).1 = PhiF θ t.1 := rfl

theorem Phi_face (θ : G →* Circle) (N : ℕ) (ℓ : Fin (N + 1) → G)
    (x : stdSimplex ℝ (Fin (N + 1))) :
    Phi θ (face N ℓ x) = stage N ⟨joinVec (x, fun j => θ (ℓ j)), joinVec_mem _⟩ :=
  Subtype.ext (PhiF_faceF θ N ℓ x.1)

/-- `Φ` is continuous (checked on the closed faces). -/
theorem continuous_Phi (θ : G →* Circle) : Continuous (Phi θ) := by
  refine continuous_of_face fun N ℓ => ?_
  have : Phi θ ∘ face N ℓ = fun x => stage N ⟨joinVec (x, fun j => θ (ℓ j)), joinVec_mem _⟩ :=
    funext fun x => Phi_face θ N ℓ x
  rw [this]
  exact (continuous_stage N).comp (((continuous_joinVec N).comp
    (continuous_id.prodMk continuous_const)).subtype_mk _)

/-- **Equivariance** for the converted right actions: `Φ(x · g) = Φ(x) · θ(g)`. -/
theorem Phi_op_smul (θ : G →* Circle) (g : G) (t : EM G) :
    Phi θ (MulOpposite.op g • t) = MulOpposite.op (θ g) • Phi θ t := by
  obtain ⟨N, ℓ, x, rfl⟩ := exists_face t
  apply Subtype.ext
  rw [op_smul_eq, smul_face, Phi_val, CircleJoin.smul_val, Phi_val, face_val, face_val,
    PhiF_faceF, PhiF_faceF, cfac, ← extend_smul]
  congr 1
  ext j
  simp only [phiVec, map_mul, map_inv, PiLp.smul_apply, smul_eq_mul, Circle.coe_mul,
    Circle.coe_inv, MulOpposite.unop_op]
  rw [show Circle.coeHom (θ g) = (θ g : ℂ) from rfl]
  ring

theorem Phi_smul (θ : G →* Circle) (g : G) (t : EM G) :
    Phi θ (g • t) = MulOpposite.op (θ g)⁻¹ • Phi θ t := by
  rw [show g • t = MulOpposite.op g⁻¹ • t by rw [op_smul_eq, inv_inv], Phi_op_smul, map_inv]

/-- `f = B^M θ : B^M G → B_T`. -/
def BMtheta (θ : G →* Circle) : BM G → BT :=
  Quotient.lift (fun t => π (Phi θ t)) (by
    rintro a b ⟨g, rfl⟩
    show π (Phi θ (g • b)) = π (Phi θ b)
    rw [Phi_smul, π_smul])

theorem BMtheta_πM (θ : G →* Circle) (t : EM G) : BMtheta θ (πM t) = π (Phi θ t) := rfl

theorem continuous_BMtheta (θ : G →* Circle) : Continuous (BMtheta θ) :=
  Continuous.quotient_lift (continuous_π.comp (continuous_Phi θ)) _

end Phi

/-! ### Contractibility of `E^M D`

The first homotopy moves the weight at index `k` to index `k + 1` during the time interval
`[2^{-(k+1)}, 2^{-k}]` (`prog s k` is the fraction moved); index `k + 1` is already empty when
weight starts to arrive, so every intermediate point is in the join. At time one this is the shift
`(i, d) ↦ (i + 1, d)`, which is joined linearly to the vertex `(0, 1)`. -/

section Contraction

/-- The fraction `clamp(2^{k+1} s - 1)` of the weight at index `k` moved at time `s`. -/
def prog (s : ℝ) (k : ℕ) : ℝ := max 0 (min 1 (2 ^ (k + 1) * s - 1))

theorem prog_nonneg (s : ℝ) (k : ℕ) : 0 ≤ prog s k := le_max_left _ _

theorem prog_le_one (s : ℝ) (k : ℕ) : prog s k ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem prog_zero (k : ℕ) : prog 0 k = 0 := by simp [prog]

theorem prog_one (k : ℕ) : prog 1 k = 1 := by
  have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [prog, mul_one]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem prog_succ {s : ℝ} {k : ℕ} (h : 0 < prog s k) : prog s (k + 1) = 1 := by
  have h1 : 0 < 2 ^ (k + 1) * s - 1 := by
    by_contra hn
    push Not at hn
    have : prog s k = 0 := max_eq_left (min_le_of_right_le hn)
    linarith
  have : (2 : ℝ) ^ (k + 1 + 1) * s - 1 = 2 * (2 ^ (k + 1) * s - 1) + 1 := by ring
  simp only [prog]
  rw [this, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem continuous_prog (k : ℕ) : Continuous fun s : ℝ => prog s k :=
  continuous_const.max (continuous_const.min ((continuous_const.mul continuous_id).sub
    continuous_const))

/-- Multiply the weights at index `i` by `c i`. -/
def scaleF (c : ℕ → ℝ) (t : (ℕ × D) →₀ ℝ) : (ℕ × D) →₀ ℝ :=
  Finsupp.onFinset t.support (fun k => c k.1 * t k) fun _ hk =>
    Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk)

@[simp] theorem scaleF_apply (c : ℕ → ℝ) (t : (ℕ × D) →₀ ℝ) (k : ℕ × D) :
    scaleF c t k = c k.1 * t k := rfl

theorem scaleF_sum (c : ℕ → ℝ) (t : (ℕ × D) →₀ ℝ) :
    (scaleF c t).sum (fun _ a => a) = ∑ k ∈ t.support, c k.1 * t k :=
  Finsupp.onFinset_sum _ fun _ => rfl

/-- The index shift `(i, d) ↦ (i + 1, d)`. -/
def shiftEmbJ : ℕ × D ↪ ℕ × D :=
  ⟨fun k => (k.1 + 1, k.2), fun a b h => by
    simp only [Prod.mk.injEq, Nat.add_right_cancel_iff] at h
    exact Prod.ext h.1 h.2⟩

/-- The shift of a finite-support function. -/
def shiftJ (t : (ℕ × D) →₀ ℝ) : (ℕ × D) →₀ ℝ := Finsupp.embDomain shiftEmbJ t

@[simp] theorem shiftJ_zero (t : (ℕ × D) →₀ ℝ) (d : D) : shiftJ t (0, d) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by
    rintro ⟨k, hk⟩
    exact Nat.succ_ne_zero _ (congrArg Prod.fst hk))

@[simp] theorem shiftJ_succ (t : (ℕ × D) →₀ ℝ) (i : ℕ) (d : D) : shiftJ t (i + 1, d) = t (i, d) :=
  Finsupp.embDomain_apply_self shiftEmbJ t (i, d)

theorem shiftJ_sum (t : (ℕ × D) →₀ ℝ) :
    (shiftJ t).sum (fun _ a => a) = t.sum (fun _ a => a) := Finsupp.sum_embDomain

/-- The first homotopy at time `s`. -/
def H1F (s : ℝ) (t : (ℕ × D) →₀ ℝ) : (ℕ × D) →₀ ℝ :=
  scaleF (fun j => 1 - prog s j) t + shiftJ (scaleF (prog s) t)

theorem H1F_zero (s : ℝ) (t : (ℕ × D) →₀ ℝ) (d : D) :
    H1F s t (0, d) = (1 - prog s 0) * t (0, d) := by
  simp [H1F]

theorem H1F_succ (s : ℝ) (t : (ℕ × D) →₀ ℝ) (i : ℕ) (d : D) :
    H1F s t (i + 1, d) = (1 - prog s (i + 1)) * t (i + 1, d) + prog s i * t (i, d) := by
  simp [H1F]

theorem H1F_mem (s : ℝ) (t : EM D) :
    (∀ k, 0 ≤ H1F s t.1 k) ∧ (H1F s t.1).sum (fun _ a => a) = 1 ∧
      ∀ i d d', H1F s t.1 (i, d) ≠ 0 → H1F s t.1 (i, d') ≠ 0 → d = d' := by
  have h1 : ∀ j, 0 ≤ 1 - prog s j := fun j => sub_nonneg.2 (prog_le_one s j)
  refine ⟨fun ⟨i, d⟩ => ?_, ?_, fun i d d' h h' => ?_⟩
  · cases i with
    | zero => rw [H1F_zero]; exact mul_nonneg (h1 _) (t.2.1 _)
    | succ i => rw [H1F_succ]; exact add_nonneg (mul_nonneg (h1 _) (t.2.1 _))
                  (mul_nonneg (prog_nonneg _ _) (t.2.1 _))
  · rw [H1F, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), shiftJ_sum, scaleF_sum,
      scaleF_sum, ← Finset.sum_add_distrib]
    calc _ = ∑ k ∈ t.1.support, t.1 k := Finset.sum_congr rfl fun k _ => by ring
      _ = 1 := t.2.2.1
  · cases i with
    | zero =>
      rw [H1F_zero] at h h'
      exact t.2.2.2 0 d d' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')
    | succ i =>
      rw [H1F_succ] at h h'
      rcases (prog_nonneg s i).lt_or_eq with hp | hp
      · rw [prog_succ hp, sub_self, zero_mul, zero_add] at h h'
        exact t.2.2.2 i d d' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')
      · rw [← hp, zero_mul, add_zero] at h h'
        exact t.2.2.2 _ d d' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')

/-- The first homotopy `I × E^M D → E^M D`. -/
def H1 (p : I × EM D) : EM D := ⟨H1F p.1 p.2.1, H1F_mem _ _⟩

theorem continuous_faceF_apply (N : ℕ) (ℓ : Fin (N + 1) → D) (k : ℕ × D) :
    Continuous fun x : Fin (N + 1) → ℝ => faceF N ℓ x k := by
  obtain ⟨i, d⟩ := k
  simp only [faceF_apply]
  split_ifs
  exacts [continuous_apply _, continuous_const, continuous_const]

theorem faceF_ne_zero {N : ℕ} {ℓ : Fin (N + 1) → D} {x : Fin (N + 1) → ℝ} {i : ℕ} {d : D}
    (h : faceF N ℓ x (i, d) ≠ 0) : i < N + 1 ∧ d ∈ Finset.univ.image ℓ := by
  rw [faceF_apply] at h
  split_ifs at h with h1 h2
  · exact ⟨h1, Finset.mem_image.2 ⟨_, Finset.mem_univ _, h2⟩⟩
  all_goals exact absurd rfl h

variable [Group D]

attribute [local instance] inhabitedOfGroup

/-- The support set used for maps out of `I × Δ^N`. -/
def suppSet (N : ℕ) (ℓ : Fin (N + 1) → D) : Finset (ℕ × D) :=
  Finset.range (N + 2) ×ˢ (Finset.univ.image ℓ ∪ {1})

theorem continuous_H1 : Continuous (H1 (D := D)) := by
  refine continuous_of_face_prod fun N ℓ => ?_
  refine continuous_of_coord (suppSet N ℓ) ?_ ?_
  · rintro ⟨s, x⟩ ⟨i, d⟩ hk
    by_contra hne
    apply hk
    simp only [suppSet, Finset.mem_product, Finset.mem_range, Finset.mem_union]
    change H1F s (faceF N ℓ x.1) (i, d) ≠ 0 at hne
    cases i with
    | zero =>
      rw [H1F_zero] at hne
      exact ⟨by omega, Or.inl (faceF_ne_zero (right_ne_zero_of_mul hne)).2⟩
    | succ i =>
      rw [H1F_succ] at hne
      by_cases h0 : faceF N ℓ x.1 (i + 1, d) = 0
      · rw [h0, mul_zero, zero_add] at hne
        have := faceF_ne_zero (right_ne_zero_of_mul hne)
        exact ⟨by omega, Or.inl this.2⟩
      · have := faceF_ne_zero h0
        exact ⟨by omega, Or.inl this.2⟩
  · rintro ⟨i, d⟩
    have hs : ∀ j, Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) => prog (p.1 : ℝ) j :=
      fun j => (continuous_prog j).comp (continuous_subtype_val.comp continuous_fst)
    have hx : ∀ k, Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) => faceF N ℓ p.2.1 k :=
      fun k => (continuous_faceF_apply N ℓ k).comp (continuous_subtype_val.comp continuous_snd)
    cases i with
    | zero =>
      change Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) =>
        H1F (p.1 : ℝ) (faceF N ℓ p.2.1) (0, d)
      simp only [H1F_zero]
      exact (continuous_const.sub (hs 0)).mul (hx _)
    | succ i =>
      change Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) =>
        H1F (p.1 : ℝ) (faceF N ℓ p.2.1) (i + 1, d)
      simp only [H1F_succ]
      exact ((continuous_const.sub (hs _)).mul (hx _)).add ((hs i).mul (hx _))

/-- The shift `(i, d) ↦ (i + 1, d)` on `E^M D`. -/
def shiftEM (t : EM D) : EM D := H1 (1, t)

omit [Group D] in
theorem shiftEM_val (t : EM D) : (shiftEM t).1 = shiftJ t.1 := by
  ext ⟨i, d⟩
  show H1F 1 t.1 (i, d) = _
  cases i with
  | zero => simp [H1F_zero, prog_one]
  | succ i => simp [H1F_succ, prog_one]

omit [Group D] in
theorem H1_zero (t : EM D) : H1 (0, t) = t := by
  apply Subtype.ext
  ext ⟨i, d⟩
  show H1F 0 t.1 (i, d) = _
  cases i with
  | zero => simp [H1F_zero, prog_zero]
  | succ i => simp [H1F_succ, prog_zero]

/-- The shift as a continuous self-map. -/
def shiftC : C(EM D, EM D) :=
  ⟨shiftEM, continuous_H1.comp (continuous_const.prodMk continuous_id)⟩

/-- **First homotopy** `id ≃ shift`. -/
def homotopyShiftM : ContinuousMap.Homotopy (ContinuousMap.id (EM D)) shiftC where
  toFun := H1
  continuous_toFun := continuous_H1
  map_zero_left t := H1_zero t
  map_one_left _ := rfl

/-- The second homotopy at time `s`: `(1 - s) S(t) + s (0, 1)`. -/
def H2F (s : ℝ) (t : (ℕ × D) →₀ ℝ) : (ℕ × D) →₀ ℝ :=
  (1 - s) • shiftJ t + s • Finsupp.single (0, 1) 1

theorem H2F_zero (s : ℝ) (t : (ℕ × D) →₀ ℝ) (d : D) :
    H2F s t (0, d) = if d = 1 then s else 0 := by
  simp only [H2F, Finsupp.add_apply, Finsupp.smul_apply, shiftJ_zero, smul_eq_mul, mul_zero,
    zero_add, Finsupp.single_apply, Prod.mk.injEq, true_and]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

theorem H2F_succ (s : ℝ) (t : (ℕ × D) →₀ ℝ) (i : ℕ) (d : D) :
    H2F s t (i + 1, d) = (1 - s) * t (i, d) := by
  simp [H2F]

theorem H2F_mem (s : I) (t : EM D) :
    (∀ k, 0 ≤ H2F s t.1 k) ∧ (H2F s t.1).sum (fun _ a => a) = 1 ∧
      ∀ i d d', H2F s t.1 (i, d) ≠ 0 → H2F s t.1 (i, d') ≠ 0 → d = d' := by
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : 0 ≤ 1 - (s : ℝ) := sub_nonneg.2 s.2.2
  refine ⟨fun ⟨i, d⟩ => ?_, ?_, fun i d d' h h' => ?_⟩
  · cases i with
    | zero => rw [H2F_zero]; split_ifs <;> simp [hs0]
    | succ i => rw [H2F_succ]; exact mul_nonneg hs1 (t.2.1 _)
  · rw [H2F, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl),
      Finsupp.sum_single_index (by simp), ← Finsupp.smul_sum, shiftJ_sum, t.2.2.1]
    simp
  · cases i with
    | zero =>
      rw [H2F_zero] at h h'
      split_ifs at h h' with h1 h2
      · exact h1.trans h2.symm
      all_goals exact absurd rfl ‹_›
    | succ i =>
      rw [H2F_succ] at h h'
      exact t.2.2.2 i d d' (right_ne_zero_of_mul h) (right_ne_zero_of_mul h')

/-- The second homotopy `I × E^M D → E^M D`. -/
def H2 (p : I × EM D) : EM D := ⟨H2F p.1 p.2.1, H2F_mem _ _⟩

theorem continuous_H2 : Continuous (H2 (D := D)) := by
  refine continuous_of_face_prod fun N ℓ => ?_
  refine continuous_of_coord (suppSet N ℓ) ?_ ?_
  · rintro ⟨s, x⟩ ⟨i, d⟩ hk
    by_contra hne
    apply hk
    simp only [suppSet, Finset.mem_product, Finset.mem_range, Finset.mem_union,
      Finset.mem_singleton]
    change H2F s (faceF N ℓ x.1) (i, d) ≠ 0 at hne
    cases i with
    | zero =>
      rw [H2F_zero] at hne
      split_ifs at hne with h1
      · exact ⟨by omega, Or.inr h1⟩
      · exact absurd rfl hne
    | succ i =>
      rw [H2F_succ] at hne
      have := faceF_ne_zero (right_ne_zero_of_mul hne)
      exact ⟨by omega, Or.inl this.2⟩
  · rintro ⟨i, d⟩
    have hx : ∀ k, Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) => faceF N ℓ p.2.1 k :=
      fun k => (continuous_faceF_apply N ℓ k).comp (continuous_subtype_val.comp continuous_snd)
    have hs : Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    cases i with
    | zero =>
      change Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) =>
        H2F (p.1 : ℝ) (faceF N ℓ p.2.1) (0, d)
      simp only [H2F_zero]
      split_ifs
      exacts [hs, continuous_const]
    | succ i =>
      change Continuous fun p : I × stdSimplex ℝ (Fin (N + 1)) =>
        H2F (p.1 : ℝ) (faceF N ℓ p.2.1) (i + 1, d)
      simp only [H2F_succ]
      exact (continuous_const.sub hs).mul (hx _)

/-- **Second homotopy** `shift ≃ const e0`. -/
def homotopyBaseM : ContinuousMap.Homotopy (shiftC (D := D)) (ContinuousMap.const (EM D) e0) where
  toFun := H2
  continuous_toFun := continuous_H2
  map_zero_left t := Subtype.ext (by
    show H2F 0 t.1 = (shiftEM t).1
    rw [shiftEM_val]
    simp [H2F])
  map_one_left t := Subtype.ext (by
    show H2F 1 t.1 = Finsupp.single (0, 1) 1
    simp [H2F])

/-- The contraction of `E^M D` to the distinguished point. -/
def contractionM : ContinuousMap.Homotopy (ContinuousMap.id (EM D))
    (ContinuousMap.const (EM D) e0) :=
  homotopyShiftM.trans homotopyBaseM

/-- **`E^M D` is contractible.** -/
instance : ContractibleSpace (EM D) :=
  (contractible_iff_id_nullhomotopic (EM D)).2 ⟨e0, ⟨contractionM⟩⟩

end Contraction

/-! ### `B^M D` is Hausdorff

The invariants `M_{i,j,c}(t) = Σ_d t_{i,d} t_{j,dc}` are continuous, invariant under the left
action, and separate orbits. -/

section Hausdorff

variable [Group D]

attribute [local instance] inhabitedOfGroup

/-- `M_{i,j,c}(t) = Σ_d t_{i,d} t_{j,dc}`. -/
def MF (i j : ℕ) (c : D) (t : (ℕ × D) →₀ ℝ) : ℝ :=
  t.sum fun k a => if k.1 = i then a * t (j, k.2 * c) else 0

theorem MF_of_ne {i j : ℕ} {c : D} {t : EM D} {d : D} (hd : t.1 (i, d) ≠ 0) :
    MF i j c t.1 = t.1 (i, d) * t.1 (j, d * c) := by
  rw [MF, Finsupp.sum, Finset.sum_eq_single (i, d)]
  · simp
  · rintro ⟨i', d'⟩ hk hne
    split_ifs with h
    · subst h
      exact absurd (by rw [t.2.2.2 _ _ _ (Finsupp.mem_support_iff.1 hk) hd]) hne
    · rfl
  · intro h
    exact absurd (Finsupp.notMem_support_iff.1 h) hd

theorem MF_of_forall {i j : ℕ} {c : D} {t : EM D} (h : ∀ d, t.1 (i, d) = 0) :
    MF i j c t.1 = 0 := by
  refine Finset.sum_eq_zero fun ⟨i', d'⟩ _ => ?_
  show (if i' = i then _ else _) = _
  split_ifs with h'
  · subst h'; simp [h]
  · rfl

theorem MF_smul (i j : ℕ) (c g : D) (t : EM D) : MF i j c (g • t).1 = MF i j c t.1 := by
  by_cases h : ∃ d, t.1 (i, d) ≠ 0
  · obtain ⟨d, hd⟩ := h
    have hd' : (g • t).1 (i, g * d) ≠ 0 := by rw [em_smul_apply, inv_mul_cancel_left]; exact hd
    rw [MF_of_ne hd', MF_of_ne hd, em_smul_apply, em_smul_apply, inv_mul_cancel_left, mul_assoc,
      inv_mul_cancel_left]
  · push Not at h
    rw [MF_of_forall h, MF_of_forall (fun d => by rw [em_smul_apply]; exact h _)]

theorem continuous_MF (i j : ℕ) (c : D) : Continuous fun t : EM D => MF i j c t.1 := by
  refine continuous_of_face fun N ℓ => ?_
  have : (fun t : EM D => MF i j c t.1) ∘ face N ℓ = fun x =>
      ∑ m : Fin (N + 1), if (m : ℕ) = i then x.1 m * faceF N ℓ x.1 (j, ℓ m * c) else 0 := by
    funext x
    exact faceF_sum N ℓ x.1 (fun k a => if k.1 = i then a * faceF N ℓ x.1 (j, k.2 * c) else 0)
      fun k => by simp
  rw [this]
  refine continuous_finsetSum _ fun m _ => ?_
  split_ifs
  · exact ((continuous_apply m).comp continuous_subtype_val).mul
      ((continuous_faceF_apply N ℓ _).comp continuous_subtype_val)
  · exact continuous_const

/-- The invariant `M_{i,j,c}` on `B^M D`. -/
def MB (i j : ℕ) (c : D) : BM D → ℝ :=
  Quotient.lift (fun t : EM D => MF i j c t.1) (by
    rintro a b ⟨g, rfl⟩
    exact MF_smul i j c g b)

theorem continuous_MB (i j : ℕ) (c : D) : Continuous (MB (D := D) i j c) :=
  Continuous.quotient_lift (continuous_MF i j c) _

theorem πM_eq_of_MF {t t' : EM D} (h : ∀ i j c, MF i j c t.1 = MF i j c t'.1) :
    πM t = πM t' := by
  obtain ⟨⟨i₀, d₀⟩, hk⟩ := exists_ne_zero t
  have hpos : 0 < t.1 (i₀, d₀) := lt_of_le_of_ne (t.2.1 _) (Ne.symm hk)
  have hsq := h i₀ i₀ 1
  rw [MF_of_ne hk, mul_one] at hsq
  have hex : ∃ d, t'.1 (i₀, d) ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [MF_of_forall hn] at hsq
    exact (mul_self_pos.2 hk).ne' hsq
  obtain ⟨d₁, hd₁⟩ := hex
  rw [MF_of_ne hd₁, mul_one] at hsq
  have hpos' : 0 < t'.1 (i₀, d₁) := lt_of_le_of_ne (t'.2.1 _) (Ne.symm hd₁)
  have hw : t.1 (i₀, d₀) = t'.1 (i₀, d₁) := by nlinarith
  refine (πM_eq_iff.2 ⟨d₁ * d₀⁻¹, Subtype.ext ?_⟩).symm
  ext ⟨j, d⟩
  rw [em_smul_apply]
  have := h i₀ j (d₁⁻¹ * d)
  rw [MF_of_ne hk, MF_of_ne hd₁, ← hw, mul_inv_cancel_left] at this
  have := mul_left_cancel₀ hpos.ne' this
  rw [← this, mul_inv_rev, inv_inv, mul_assoc]

instance : T2Space (BM D) :=
  T2Space.of_injective_continuous (f := fun b : BM D => fun p : ℕ × ℕ × D => MB p.1 p.2.1 p.2.2 b)
    (by
      intro a b hab
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact πM_eq_of_MF fun i j c => congrFun hab (i, j, c))
    (continuous_pi fun p => continuous_MB p.1 p.2.1 p.2.2)

end Hausdorff

end StableAdams.ArithmeticFractureSquare.CircleJoin
