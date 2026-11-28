module

public import StableAdams.Topology.Homotopy.Telescope.Cellular
public import StableAdams.Topology.CWComplex.CellularApproximation.Telescope
public import StableAdams.Topology.Homotopy.MappingPathSpace.PathFiberSquareEquiv
public import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.TriadEquivalence
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.CWTriad
import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MetricRealizationTriad
import StableAdams.Topology.Homotopy.Telescope.QuotientTopology
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cellular mapping cylinder as a Hausdorff CW triad

For a cellular map `g : A → B` of Hausdorff CW complexes (structured on `univ`) the cylinder is
realized as the cellular telescope (`Telescope.telCW`, built from the product cells)
of the sequence `A →g B →id B →id ⋯`. Its first strip is the
mapping cylinder of `g`; the remaining strips form the cylinder `B × [1, ∞)` over the target,
which the deformation `cylHomotopy` collapses as well. Concretely:

* `Lev`, `levMap`, `Cyl g := Tel (Lev A B) (levMap g)` with `cylCW`: the CW structure.
* `bottomSubcomplex`: `U = i₀(A)`, the vertex copies of the cells of `A` at height `0`.
* `top`, `proj`: `B → Cyl g` at height `1` and the projection `Cyl g → B`, with
  `proj ∘ i₀ = g` (`proj_comp_bottom`, by `rfl`) and `proj ∘ top = id`.
* `cylHomotopy`: `top ∘ proj ≃ id`, constant on `top b` for every `b` (in particular on the
  target vertex) — so `proj` is a based homotopy equivalence (`projBasedData`).
* `isEmbedding_bottom`, `pathFiberHomeomorph`: `P(i₀; top v) ≃ₜ PathSpace(U, V)` by forgetting
  the source coordinate, inverse `γ ↦ (i₀⁻¹ γ(0), γ)`.
* `hasCWType_pathFiber_cellular`: for a vertex `v` of `B`, the ordinary path fiber `P(g; v)` has
  Hausdorff CW type (`cw_finite_path_triad_type` + the path-fiber coherence interface).
-/

open Set Topology unitInterval Metric
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Triad
  StableAdams.ArithmeticFractureSquare.CWCylinder

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.MappingPathCW

/-! ### The level sequence `A → B → B → ⋯` -/

section Levels

variable (A B : Type u)

/-- The levels of the sequence `A →g B →id B →id ⋯`. -/
def Lev : ℕ → Type u
  | 0 => A
  | _ + 1 => B

variable [TopologicalSpace A] [TopologicalSpace B]

instance instTopLev : ∀ n, TopologicalSpace (Lev A B n)
  | 0 => (inferInstance : TopologicalSpace A)
  | _ + 1 => (inferInstance : TopologicalSpace B)

variable {A B}

/-- The structure maps `g, id, id, …`. -/
def levMap (g : C(A, B)) : ∀ n, C(Lev A B n, Lev A B (n + 1))
  | 0 => g
  | _ + 1 => ContinuousMap.id B

instance instT2Lev [T2Space A] [T2Space B] : ∀ n, T2Space (Lev A B n)
  | 0 => (inferInstance : T2Space A)
  | _ + 1 => (inferInstance : T2Space B)

end Levels

/-! ### The cylinder -/

section Cyl

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- The (telescopic) mapping cylinder of `g`. -/
abbrev Cyl (g : C(A, B)) : Type u := Tel (Lev A B) (levMap g)

variable (g : C(A, B))

/-- The bottom inclusion `i₀ : A → Cyl g`. -/
def bottom : C(A, Cyl g) := incl (f := levMap g) 0

/-- The top inclusion `B → Cyl g` at height `1`. -/
def top : C(B, Cyl g) := incl (f := levMap g) 1

/-- The strip maps of the projection. -/
def projStrip : ∀ n, C(Lev A B n × I, B)
  | 0 => g.comp ContinuousMap.fst
  | _ + 1 => ContinuousMap.fst

/-- The projection `Cyl g → B`. -/
def proj : C(Cyl g, B) :=
  ⟨Quot.lift (fun p : Σ n, Lev A B n × I => projStrip g p.1 p.2) (by
      rintro _ _ ⟨n, x⟩
      cases n <;> rfl),
    continuous_lift (f := levMap g) (projStrip g) (fun n x => by cases n <;> rfl)⟩

@[simp] theorem proj_strip_zero (a : A) (s : I) : proj g (strip (f := levMap g) 0 (a, s)) = g a :=
  rfl

@[simp] theorem proj_strip_succ (n : ℕ) (b : B) (s : I) :
    proj g (strip (f := levMap g) (n + 1) (b, s)) = b := rfl

theorem proj_comp_bottom : (proj g).comp (bottom g) = g := rfl

theorem proj_comp_top : (proj g).comp (top g) = ContinuousMap.id B := rfl

/-! ### The collapse of the tail `B × [1, ∞)` -/

/-- `ψ k (b, u)` is the point of height `1 + u` over `b`, for `0 ≤ u ≤ k + 1`, clamped below. -/
def psiFun : ℕ → B × ℝ → Cyl g
  | 0 => fun q => strip (f := levMap g) 1 (q.1, projIcc 0 1 zero_le_one q.2)
  | k + 1 => fun q => if q.2 ≤ (k : ℝ) + 1 then psiFun k q else
      strip (f := levMap g) (k + 2) (q.1, projIcc 0 1 zero_le_one (q.2 - ((k : ℝ) + 1)))

theorem psiFun_succ_of_le {k : ℕ} {q : B × ℝ} (h : q.2 ≤ (k : ℝ) + 1) :
    psiFun g (k + 1) q = psiFun g k q := ite_eq_left_of_eq_true _ _ (eq_true h)

theorem psiFun_of_ge (k : ℕ) (b : B) {u : ℝ} (h : (k : ℝ) + 1 ≤ u) :
    psiFun g k (b, u) = incl (f := levMap g) (k + 2) b := by
  induction k with
  | zero =>
    change strip (f := levMap g) 1 (b, projIcc 0 1 zero_le_one u) = _
    rw [projIcc_of_right_le _ (by simpa using h)]
    exact strip_one (f := levMap g) 1 b
  | succ k ih =>
    have hlt : ¬ u ≤ ((k : ℝ) + 1) := by push_cast at h; linarith
    change (if u ≤ (k : ℝ) + 1 then psiFun g k (b, u) else
      strip (f := levMap g) (k + 2) (b, projIcc 0 1 zero_le_one (u - ((k : ℝ) + 1)))) = _
    rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), projIcc_of_right_le _ (by push_cast at h; linarith)]
    exact strip_one (f := levMap g) (k + 2) b

theorem psiFun_of_le_one (k : ℕ) (b : B) {u : ℝ} (h : u ≤ 1) :
    psiFun g k (b, u) = strip (f := levMap g) 1 (b, projIcc 0 1 zero_le_one u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [psiFun_succ_of_le g (by change u ≤ (k : ℝ) + 1; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
    exact ih

theorem psiFun_window (k : ℕ) (b : B) {u : ℝ} (h₀ : (k : ℝ) ≤ u) (h₁ : u ≤ (k : ℝ) + 1) :
    psiFun g k (b, u) = strip (f := levMap g) (k + 1) (b, projIcc 0 1 zero_le_one (u - k)) := by
  cases k with
  | zero => simp only [Nat.cast_zero, sub_zero]; rfl
  | succ k =>
    change (if u ≤ (k : ℝ) + 1 then psiFun g k (b, u) else
      strip (f := levMap g) (k + 2) (b, projIcc 0 1 zero_le_one (u - ((k : ℝ) + 1)))) = _
    push_cast at h₀ h₁ ⊢
    split_ifs with h
    · have hu : u = (k : ℝ) + 1 := le_antisymm h h₀
      rw [psiFun_of_ge g k b h₀, hu, sub_self, projIcc_left]
      rfl
    · rfl

theorem continuous_psiFun (k : ℕ) : Continuous (psiFun g k) := by
  induction k with
  | zero =>
    exact (strip (f := levMap g) 1).continuous.comp
      (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  | succ k ih =>
    refine Continuous.if_le ih ?_ continuous_snd continuous_const ?_
    · exact (strip (f := levMap g) (k + 2)).continuous.comp
        (continuous_fst.prodMk (continuous_projIcc.comp (continuous_snd.sub continuous_const)))
    · intro q hq
      rw [show q = (q.1, q.2) from rfl, hq, psiFun_of_ge g k q.1 le_rfl, sub_self, projIcc_left]
      rfl

/-- The strips of the collapse homotopy: `(a, s), t ↦ v₀(a, s + t(1 - s))` on the first strip,
`(b, s), t ↦ ψ(b, (m + s)(1 - t))` on the strip of height `m + 1`. -/
def cylStrip : ∀ n, (Lev A B n × I) × I → Cyl g
  | 0 => fun p => strip (f := levMap g) 0
      (p.1.1, projIcc 0 1 zero_le_one ((p.1.2 : ℝ) + p.2 * (1 - p.1.2)))
  | m + 1 => fun p => psiFun g m (p.1.1, ((m : ℝ) + p.1.2) * (1 - p.2))

theorem continuous_cylStrip (n : ℕ) : Continuous (cylStrip g n) := by
  cases n with
  | zero =>
    exact (strip (f := levMap g) 0).continuous.comp (continuous_fst.fst.prodMk
      (continuous_projIcc.comp (by fun_prop)))
  | succ m =>
    exact (continuous_psiFun g m).comp (continuous_fst.fst.prodMk (by fun_prop))

theorem cylStrip_seam (n : ℕ) (x : Lev A B n) (t : I) :
    cylStrip g n ((x, 1), t) = cylStrip g (n + 1) ((levMap g n x, 0), t) := by
  cases n with
  | zero =>
    change strip (f := levMap g) 0 (x, projIcc 0 1 zero_le_one (((1 : I) : ℝ) + t * (1 - 1))) =
      psiFun g 0 (g x, ((0 : ℕ) + ((0 : I) : ℝ)) * (1 - t))
    simp only [Set.Icc.coe_one, sub_self, mul_zero, add_zero, Nat.cast_zero, Set.Icc.coe_zero,
      zero_mul]
    rw [projIcc_right, show psiFun g 0 (g x, 0) = strip (f := levMap g) 1 (g x, 0) by
      change strip _ (_, projIcc 0 1 _ 0) = _
      rw [projIcc_left]
      rfl]
    exact strip_one (f := levMap g) 0 x
  | succ m =>
    change psiFun g m (x, ((m : ℝ) + ((1 : I) : ℝ)) * (1 - t)) =
      psiFun g (m + 1) (x, (((m + 1 : ℕ) : ℝ) + ((0 : I) : ℝ)) * (1 - t))
    rw [psiFun_succ_of_le g]
    · simp
    · change (((m + 1 : ℕ) : ℝ) + ((0 : I) : ℝ)) * (1 - t) ≤ (m : ℝ) + 1
      push_cast
      nlinarith [t.2.1, t.2.2, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

/-- **The collapse homotopy** `top ∘ proj ≃ id` on the cylinder. -/
def cylHomotopy : ContinuousMap.Homotopy ((top g).comp (proj g)) (ContinuousMap.id (Cyl g)) where
  toFun q := Quot.lift (fun p : Σ n, Lev A B n × I => cylStrip g p.1 (p.2, σ q.1)) (by
      rintro _ _ ⟨n, x⟩
      exact cylStrip_seam g n x (σ q.1)) q.2
  continuous_toFun := by
    have h : Continuous fun q : Cyl g × I =>
        Quot.lift (fun p : Σ n, Lev A B n × I => cylStrip g p.1 (p.2, σ q.2)) (by
          rintro _ _ ⟨n, x⟩
          exact cylStrip_seam g n x (σ q.2)) q.1 := by
      rw [continuous_homotopy_iff]
      intro n
      exact (continuous_cylStrip g n).comp (continuous_fst.prodMk (continuous_symm.comp
        continuous_snd))
    exact h.comp continuous_swap
  map_zero_left q := by
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨n, x, s⟩ := p
      cases n with
      | zero =>
        change strip (f := levMap g) 0 (x, projIcc 0 1 zero_le_one ((s : ℝ) + (σ 0 : ℝ) * (1 - s)))
          = strip (f := levMap g) 1 (g x, 0)
        simp only [symm_zero, Set.Icc.coe_one, one_mul, add_sub_cancel, projIcc_right]
        exact strip_one (f := levMap g) 0 x
      | succ m =>
        change psiFun g m (x, ((m : ℝ) + s) * (1 - (σ 0 : ℝ))) = strip (f := levMap g) 1 (x, 0)
        simp only [symm_zero, Set.Icc.coe_one, sub_self, mul_zero]
        rw [psiFun_of_le_one g m x zero_le_one, projIcc_left]
        rfl
  map_one_left q := by
    induction q using Quot.ind with
    | mk p =>
      obtain ⟨n, x, s⟩ := p
      cases n with
      | zero =>
        change strip (f := levMap g) 0 (x, projIcc 0 1 zero_le_one ((s : ℝ) + (σ 1 : ℝ) * (1 - s)))
          = strip (f := levMap g) 0 (x, s)
        simp only [symm_one, Set.Icc.coe_zero, zero_mul, add_zero, projIcc_val]
      | succ m =>
        change psiFun g m (x, ((m : ℝ) + s) * (1 - (σ 1 : ℝ))) = strip (f := levMap g) (m + 1) (x, s)
        simp only [symm_one, Set.Icc.coe_zero, sub_zero, mul_one]
        rw [psiFun_window g m x (by linarith [s.2.1]) (by linarith [s.2.2]), add_sub_cancel_left,
          projIcc_val]

theorem cylHomotopy_top (t : I) (b : B) : cylHomotopy g (t, top g b) = top g b := by
  change psiFun g 0 (b, (((0 : ℕ) : ℝ) + ((0 : I) : ℝ)) * (1 - (σ t : ℝ))) = _
  simp only [Nat.cast_zero, Set.Icc.coe_zero, add_zero, zero_mul]
  rw [psiFun_of_le_one g 0 b zero_le_one, projIcc_left]
  rfl

/-- The projection `Cyl g → B` as based homotopy-equivalence data at `top v ↦ v`. -/
def projBasedData (v : B) : BasedHtpyEquivData (Cyl g) B (top g v) v where
  e := proj g
  c := top g
  η := cylHomotopy g
  ε := ContinuousMap.Homotopy.refl (ContinuousMap.id B)
  e_mem _ h := by rw [mem_singleton_iff.1 h]; rfl
  c_mem _ h := by rw [mem_singleton_iff.1 h]; rfl
  η_const _ h t := by rw [mem_singleton_iff.1 h]; exact cylHomotopy_top g t v
  ε_const _ h _ := by rw [mem_singleton_iff.1 h]; rfl

/-- The identity homotopy-equivalence data. -/
def idData (A : Type u) [TopologicalSpace A] : HtpyEquivData A A where
  e := ContinuousMap.id A
  c := ContinuousMap.id A
  η := ContinuousMap.Homotopy.refl (ContinuousMap.id A)
  ε := ContinuousMap.Homotopy.refl (ContinuousMap.id A)

/-- `P(i₀; top v) ≃ₕ P(g; v)` (path-fiber coherence for the square `proj ∘ i₀ = g`). -/
def bottomFiberEquiv (v : B) :
    ContinuousMap.HomotopyEquiv (pathFiber (bottom g) (top g v)) (pathFiber g v) :=
  fiberEquivalence g (bottom g) (idData A) (projBasedData g v)
    (ContinuousMap.Homotopy.refl g)

/-! ### The bottom inclusion is an embedding -/

theorem isEmbedding_bottom : IsEmbedding (bottom g) := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.1 (bottom g).continuous) ?_⟩,
    incl_injective (f := levMap g) 0⟩
  intro U hU
  let U' : Set (Lev A B 0) := U
  refine isOpen_induced_iff.2 ⟨Nbhd (levMap g) 0 U', isOpen_nbhd (X := Lev A B) hU, ?_⟩
  ext x
  have h := strip_mem_nbhd_self_iff (f := levMap g) (n := 0) (U := U') (c := x) (r := 0)
  refine h.trans ?_
  simp only [Set.Icc.coe_zero, one_div, inv_pos, Nat.ofNat_pos, and_true]
  rfl

end Cyl

/-! ### Path fibers of an embedding as triad path spaces -/

section PathFiberHomeomorph

variable {A T : Type u} [TopologicalSpace A] [TopologicalSpace T]

/-- **Forgetting the source coordinate.** For an embedding `i : A → T`, the ordinary path fiber
`P(i; w)` is homeomorphic to the space of paths in `T` (viewed in `univ`) from `range i` to `w`,
by `(a, γ) ↦ γ`, with inverse `γ ↦ (i⁻¹ γ(0), γ)`. -/
def pathFiberHomeomorph (i : C(A, T)) (hi : IsEmbedding i) (w : T) (U V : Set (univ : Set T))
    (hU : ∀ y : (univ : Set T), y ∈ U ↔ (y : T) ∈ range i)
    (hV : ∀ y : (univ : Set T), y ∈ V ↔ (y : T) = w) :
    pathFiber i w ≃ₜ PathSpace U V where
  toFun q := ⟨(⟨fun t => ⟨t, trivial⟩, by fun_prop⟩ : C(T, (univ : Set T))).comp q.1.2,
    (hU _).2 ⟨q.1.1, q.2.1.symm⟩, (hV _).2 q.2.2⟩
  invFun γ := ⟨(hi.toHomeomorph.symm ⟨(γ.1 0 : T), (hU _).1 γ.2.1⟩, (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set T), T)).comp γ.1), by
    refine ⟨?_, ?_⟩
    · change ((γ.1 0 : univ) : T) = i _
      rw [← hi.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
    · exact (hV _).1 γ.2.2⟩
  left_inv q := by
    apply Subtype.ext
    refine Prod.ext ?_ (ContinuousMap.ext fun s => rfl)
    apply hi.injective
    change i (hi.toHomeomorph.symm _) = i q.1.1
    rw [← hi.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
    exact q.2.1
  right_inv γ := by
    apply Subtype.ext
    exact ContinuousMap.ext fun s => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (ContinuousMap.continuous_postcomp _).comp (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine hi.toHomeomorph.symm.continuous.comp (Continuous.subtype_mk ?_ _)
      exact continuous_subtype_val.comp
        ((continuous_eval_const (0 : I)).comp continuous_subtype_val)
    · exact (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val

end PathFiberHomeomorph

/-! ### The CW structure and the triad -/

section CW

variable {A B : Type u} [TopologicalSpace A] [T2Space A] [Topology.CWComplex (univ : Set A)]
  [TopologicalSpace B] [T2Space B] [Topology.CWComplex (univ : Set B)]

instance instCWLev : ∀ n, Topology.CWComplex (univ : Set (Lev A B n))
  | 0 => (inferInstance : Topology.CWComplex (univ : Set A))
  | _ + 1 => (inferInstance : Topology.CWComplex (univ : Set B))

variable (g : C(A, B))
  (hg : ∀ (k : ℕ) (a : A), a ∈ (RelCWComplex.skeletonLT (univ : Set A) k : Set A) →
    g a ∈ (RelCWComplex.skeletonLT (univ : Set B) k : Set B))

include hg in
theorem levMap_cellular : ∀ n (k : ℕ) (x : Lev A B n),
    x ∈ (RelCWComplex.skeletonLT (univ : Set (Lev A B n)) k : Set (Lev A B n)) →
      levMap g n x ∈
        (RelCWComplex.skeletonLT (univ : Set (Lev A B (n + 1))) k : Set (Lev A B (n + 1)))
  | 0, k, x, hx => hg k x hx
  | _ + 1, _, _, hx => hx

/-- The CW structure of the cylinder: the cellular telescope structure. -/
@[instance_reducible]
def cylCW : Topology.CWComplex (univ : Set (Cyl g)) := telCW (levMap_cellular g hg)

/-- The bottom subcomplex `U = i₀(A)`: the vertex copies of the cells of `A` at height `0`. -/
def bottomSub : letI := cylCW g hg; Topology.CWComplex.Subcomplex (univ : Set (Cyl g)) :=
  letI := cylCW g hg
  Topology.CWComplex.Subcomplex.mk' _ (range (bottom g))
    (fun m => {c : TelCell (Lev A B) m | c.1 = 0 ∧ c.2.isLeft = true})
    (by
      rintro m ⟨⟨n, c⟩, hn, hc⟩
      simp only at hn
      subst hn
      cases c with
      | inl j =>
        rintro _ ⟨y, -, rfl⟩
        exact ⟨RelCWComplex.map m j y, rfl⟩
      | inr e => simp at hc)
    (by
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨m, ⟨⟨n, c⟩, hn, hc⟩, y, -, rfl⟩
        simp only at hn
        subst hn
        cases c with
        | inl j => exact ⟨RelCWComplex.map m j y, rfl⟩
        | inr e => simp at hc
      · rintro ⟨a, rfl⟩
        have ha : a ∈ ⋃ (m : ℕ) (j : RelCWComplex.cell (univ : Set (Lev A B 0)) m),
            RelCWComplex.openCell m j := by
          rw [Topology.CWComplex.iUnion_openCell_eq_complex]
          trivial
        obtain ⟨m, j, y, hy, rfl⟩ := mem_iUnion₂.1 ha
        exact ⟨m, ⟨⟨0, .inl j⟩, rfl, rfl⟩, y, hy, rfl⟩)

theorem coe_bottomSub : (bottomSub g hg : Set (Cyl g)) = range (bottom g) := rfl

variable {v : B} (jv : RelCWComplex.cell (univ : Set B) 0) (hjv : RelCWComplex.map 0 jv ![] = v)

/-- The target vertex `top v` as a `0`-cell of the cylinder. -/
def topCell : (cylCW g hg).cell 0 := ⟨1, .inl jv⟩

include hjv in
theorem topCell_map : (cylCW g hg).map 0 (topCell g hg jv) ![] = top g v := by
  rw [← hjv]
  rfl

/-- The vertex subcomplex `V = {top v}`. -/
def topSub : letI := cylCW g hg; Topology.CWComplex.Subcomplex (univ : Set (Cyl g)) :=
  letI := cylCW g hg
  vertexSubcomplex (topCell g hg jv)

include hjv in
theorem coe_topSub : (topSub g hg jv : Set (Cyl g)) = {top g v} := by
  let _ : Topology.CWComplex (univ : Set (Cyl g)) := cylCW g hg
  change (vertexSubcomplex (topCell g hg jv) : Set (Cyl g)) = _
  rw [coe_vertexSubcomplex]
  exact congrArg _ (topCell_map g hg jv hjv)

include hg hjv in
/-- **The cellular path fiber has CW type.** For a cellular map `g : A → B` of Hausdorff CW
complexes and a vertex `v` of `B`, the ordinary path fiber `P(g; v)` has Hausdorff CW type. -/
theorem hasCWType_pathFiber_cellular : HasCWType (pathFiber g v) := by
  let _ : Topology.CWComplex (univ : Set (Cyl g)) := cylCW g hg
  have hT := (CWFinitePathTriad.cw_finite_path_triad_type (bottomSub g hg) (topSub g hg jv)).1
  have e := pathFiberHomeomorph (bottom g) (isEmbedding_bottom g) (top g v)
    (CWFinitePathTriad.part (bottomSub g hg)) (CWFinitePathTriad.part (topSub g hg jv))
    (fun y => by
      change (y : Cyl g) ∈ (bottomSub g hg : Set (Cyl g)) ↔ _
      rw [coe_bottomSub])
    (fun y => by
      change (y : Cyl g) ∈ (topSub g hg jv : Set (Cyl g)) ↔ _
      rw [coe_topSub g hg jv hjv, mem_singleton_iff])
  exact MetricTriadPathCW.hasCWType_of_homotopyEquiv (bottomFiberEquiv g v).symm
    (MetricTriadPathCW.hasCWType_of_homotopyEquiv e.toHomotopyEquiv hT)

end CW

end StableAdams.ArithmeticFractureSquare.MappingPathCW
