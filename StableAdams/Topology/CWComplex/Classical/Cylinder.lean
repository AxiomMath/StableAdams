module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.TypeStar
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.Order.ProjIcc
public import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientMapProd

@[expose] public section

/-!
# The product-cell CW structure on a cylinder

For a CW complex `A ⊆ X` (Mathlib's classical `CWComplex`, arbitrarily many cells) in a Hausdorff
space, `A × I ⊆ X × I` carries the product-cell structure: for each `d`-cell `e` of `A` the two
`d`-cells `e × {0}`, `e × {1}` and the `(d+1)`-cell `e × (0,1)`, whose characteristic map is
`y ↦ (χ_e (tail y), (y 0 + 1)/2)` in the sup-norm ball model. The ends `A × {0}`, `A × {1}` and
`A × ∂I` are subcomplexes. For a subcomplex `A` of a CW complex `B` the double mapping cylinder
`C = A × I ∪ B × {1} ⊆ Y × I` is a subcomplex of `B × I` (so a Hausdorff CW complex) containing
`A × {0}` as a subcomplex, and `C` is homeomorphic to the quotient pushout
`(A × I) ⊔_{A × {1}} B`.
-/

open Metric Set Topology unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCylinder

/-! ### Interval and ball coordinates -/

/-- The endpoints of `I`. -/
def endpt : Bool → I
  | false => 0
  | true => 1

/-- The affine identification `[-1, 1] → I`, extended by clamping. -/
def toI (s : ℝ) : I := projIcc 0 1 zero_le_one ((s + 1) / 2)

theorem continuous_toI : Continuous toI :=
  continuous_projIcc.comp (by fun_prop)

theorem coe_toI_of_abs_le {s : ℝ} (h : |s| ≤ 1) : (toI s : ℝ) = (s + 1) / 2 := by
  rw [abs_le] at h
  simp only [toI]
  rw [projIcc_of_mem]
  constructor <;> linarith

theorem toI_two_mul_sub_one (t : I) : toI (2 * (t : ℝ) - 1) = t := by
  apply Subtype.ext
  rw [coe_toI_of_abs_le]
  · ring
  · rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

/-- The open interval `(0, 1) ⊆ I`. -/
def openI : Set I := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}

theorem mem_ball_succ {d : ℕ} (y : Fin (d + 1) → ℝ) :
    y ∈ ball (0 : Fin (d + 1) → ℝ) 1 ↔ |y 0| < 1 ∧ Fin.tail y ∈ ball (0 : Fin d → ℝ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_succ,
    Real.norm_eq_abs, Fin.tail]

theorem mem_closedBall_succ {d : ℕ} (y : Fin (d + 1) → ℝ) :
    y ∈ closedBall (0 : Fin (d + 1) → ℝ) 1 ↔
      |y 0| ≤ 1 ∧ Fin.tail y ∈ closedBall (0 : Fin d → ℝ) 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_succ,
    Real.norm_eq_abs, Fin.tail]

theorem mem_sphere_iff_closedBall {n : ℕ} (y : Fin n → ℝ) :
    y ∈ sphere (0 : Fin n → ℝ) 1 ↔ y ∈ closedBall (0 : Fin n → ℝ) 1 ∧ y ∉ ball (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  constructor
  · intro h; exact ⟨h.le, h.ge⟩
  · rintro ⟨h₁, h₂⟩; exact le_antisymm h₁ h₂

theorem two_mul_sub_one_abs_le (t : I) : |2 * (t : ℝ) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [t.2.1, t.2.2]

theorem two_mul_sub_one_abs_lt {t : I} (ht : t ∈ openI) : |2 * (t : ℝ) - 1| < 1 := by
  rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]

theorem toI_mem_openI {s : ℝ} (h : |s| < 1) : toI s ∈ openI := by
  have h' := abs_lt.1 h
  simp only [openI, mem_ofPred_eq, coe_toI_of_abs_le h.le]
  constructor <;> linarith [h'.1, h'.2]

theorem toI_of_abs_eq_one {s : ℝ} (h : |s| = 1) : toI s = 0 ∨ toI s = 1 := by
  rcases abs_eq (zero_le_one) |>.1 h with h | h
  · right; apply Subtype.ext; rw [coe_toI_of_abs_le (by rw [h]; norm_num), h]; norm_num
  · left; apply Subtype.ext; rw [coe_toI_of_abs_le (by rw [h]; norm_num), h]; norm_num

/-- A frontier inside finitely many closed cells of lower dimension, given as a finite set of
indices, yields Mathlib's `mapsTo` datum. -/
theorem exists_finset_of_finite {Y : Type*} {ι : ℕ → Type*} (F : ∀ m, ι m → Set Y) (n : ℕ)
    (s : Set (Σ m, ι m)) (hs : s.Finite) (hlt : ∀ c ∈ s, c.1 < n) {S : Set Y}
    (h : S ⊆ ⋃ c ∈ s, F c.1 c.2) : ∃ J : Π m, Finset (ι m), S ⊆ ⋃ (m < n) (j ∈ J m), F m j := by
  refine ⟨fun m => (hs.preimage (sigma_mk_injective (i := m)).injOn).toFinset, fun x hx => ?_⟩
  obtain ⟨⟨m, j⟩, hc, hxc⟩ := mem_iUnion₂.1 (h hx)
  exact mem_iUnion₂.2 ⟨m, hlt _ hc, mem_iUnion₂.2 ⟨j, by simpa using hc, hxc⟩⟩

/-! ### The cells -/

section Cells

variable {X : Type u} [TopologicalSpace X] (A : Set X) [CWComplex A]

/-- Indices of the vertical cells of dimension `n`: the `(n-1)`-cells of `A`. -/
def EdgeCell : ℕ → Type u
  | 0 => PEmpty
  | d + 1 => RelCWComplex.cell A d

/-- Indices of the product cells of dimension `n`: `e × {0}`, `e × {1}` for `n`-cells `e`, and
`e × (0,1)` for `(n-1)`-cells `e`. -/
abbrev ProdCell (n : ℕ) : Type u := (RelCWComplex.cell A n × Bool) ⊕ EdgeCell A n

variable {A}

open RelCWComplex in
theorem openCell_eq_target (n : ℕ) (j : cell A n) : openCell n j = (map n j).target := by
  rw [openCell, ← source_eq n j, PartialEquiv.image_source_eq_target]

open RelCWComplex in
/-- The characteristic map of `e × {b}`. -/
def vertMap (n : ℕ) (j : cell A n) (b : Bool) : PartialEquiv (Fin n → ℝ) (X × I) where
  toFun y := (map n j y, endpt b)
  invFun p := (map n j).symm p.1
  source := ball 0 1
  target := openCell n j ×ˢ {endpt b}
  map_source' y hy := ⟨mem_image_of_mem _ hy, rfl⟩
  map_target' p hp := by
    rw [← source_eq n j]
    exact (map n j).map_target (by rw [← openCell_eq_target]; exact hp.1)
  left_inv' y hy := (map n j).left_inv (by rwa [source_eq])
  right_inv' p hp := Prod.ext ((map n j).right_inv (by rw [← openCell_eq_target]; exact hp.1))
    hp.2.symm

open RelCWComplex in
/-- The characteristic map of `e × (0,1)`. -/
def edgeMap (d : ℕ) (j : cell A d) : PartialEquiv (Fin (d + 1) → ℝ) (X × I) where
  toFun y := (map d j (Fin.tail y), toI (y 0))
  invFun p := Fin.cons (2 * (p.2 : ℝ) - 1) ((map d j).symm p.1)
  source := ball 0 1
  target := openCell d j ×ˢ openI
  map_source' y hy := by
    rw [mem_ball_succ] at hy
    exact ⟨mem_image_of_mem _ hy.2, toI_mem_openI hy.1⟩
  map_target' p hp := by
    rw [mem_ball_succ]
    refine ⟨by simpa using two_mul_sub_one_abs_lt hp.2, ?_⟩
    rw [Fin.tail_cons, ← source_eq d j]
    exact (map d j).map_target (by rw [← openCell_eq_target]; exact hp.1)
  left_inv' y hy := by
    rw [mem_ball_succ] at hy
    simp only
    rw [(map d j).left_inv (by rw [source_eq]; exact hy.2), coe_toI_of_abs_le hy.1.le]
    conv_rhs => rw [← Fin.cons_self_tail y]
    congr 1
    ring
  right_inv' p hp := by
    simp only [Fin.tail_cons, Fin.cons_zero, toI_two_mul_sub_one]
    exact Prod.ext ((map d j).right_inv (by rw [← openCell_eq_target]; exact hp.1)) rfl

variable (A) in
/-- The characteristic maps of the product cells. -/
def prodMap : (n : ℕ) → ProdCell A n → PartialEquiv (Fin n → ℝ) (X × I)
  | n, .inl (j, b) => vertMap n j b
  | 0, .inr e => PEmpty.elim (e : PEmpty)
  | d + 1, .inr j => edgeMap d j

/-- The underlying cell of `A`. -/
def base : {n : ℕ} → ProdCell A n → Σ m, RelCWComplex.cell A m
  | n, .inl (j, _) => ⟨n, j⟩
  | 0, .inr e => PEmpty.elim (e : PEmpty)
  | d + 1, .inr j => ⟨d, j⟩

/-- The interval cell: `some b` for the vertex `endpt b`, `none` for the edge. -/
def kind : {n : ℕ} → ProdCell A n → Option Bool
  | _, .inl (_, b) => some b
  | 0, .inr e => PEmpty.elim (e : PEmpty)
  | _ + 1, .inr _ => none

/-- The open interval cell of a kind. -/
def kindSet : Option Bool → Set I
  | some b => {endpt b}
  | none => openI

/-- The closed interval cell of a kind. -/
def kindClosed : Option Bool → Set I
  | some b => {endpt b}
  | none => univ

theorem image_prod_const {α β γ : Type*} (f : α → β) (c : γ) (s : Set α) :
    (fun y => (f y, c)) '' s = (f '' s) ×ˢ {c} := by
  ext ⟨x, t⟩
  simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl, rfl⟩

open RelCWComplex in
theorem edgeMap_image_ball (d : ℕ) (j : cell A d) :
    edgeMap d j '' ball 0 1 = openCell d j ×ˢ openI := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩; exact (edgeMap d j).map_source hy
  · rintro ⟨x, t⟩ ⟨⟨z, hz, rfl⟩, ht⟩
    refine ⟨Fin.cons (2 * (t : ℝ) - 1) z, ?_, ?_⟩
    · rw [mem_ball_succ]
      exact ⟨by simpa using two_mul_sub_one_abs_lt ht, by simpa using hz⟩
    · simp only [edgeMap, Fin.tail_cons, Fin.cons_zero, toI_two_mul_sub_one]

open RelCWComplex in
theorem edgeMap_image_closedBall (d : ℕ) (j : cell A d) :
    edgeMap d j '' closedBall 0 1 = closedCell d j ×ˢ univ := by
  apply subset_antisymm
  · rintro _ ⟨y, hy, rfl⟩
    rw [mem_closedBall_succ] at hy
    exact ⟨mem_image_of_mem _ hy.2, mem_univ _⟩
  · rintro ⟨x, t⟩ ⟨⟨z, hz, rfl⟩, -⟩
    refine ⟨Fin.cons (2 * (t : ℝ) - 1) z, ?_, ?_⟩
    · rw [mem_closedBall_succ]
      exact ⟨by simpa using two_mul_sub_one_abs_le t, by simpa using hz⟩
    · simp only [edgeMap, Fin.tail_cons, Fin.cons_zero, toI_two_mul_sub_one]

open RelCWComplex in
theorem edgeMap_image_sphere_subset (d : ℕ) (j : cell A d) :
    edgeMap d j '' sphere 0 1 ⊆ cellFrontier d j ×ˢ univ ∪ closedCell d j ×ˢ {0, 1} := by
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_sphere_iff_closedBall, mem_closedBall_succ, mem_ball_succ, not_and_or] at hy
  obtain ⟨⟨h0, ht⟩, h⟩ := hy
  rcases h with h | h
  · right
    refine ⟨mem_image_of_mem _ ht, ?_⟩
    exact toI_of_abs_eq_one (le_antisymm h0 (not_lt.1 h))
  · left
    refine ⟨mem_image_of_mem _ ?_, mem_univ _⟩
    exact (mem_sphere_iff_closedBall _).2 ⟨ht, h⟩

theorem prodMap_image_ball {n : ℕ} (c : ProdCell A n) :
    prodMap A n c '' ball 0 1 = RelCWComplex.openCell (base c).1 (base c).2 ×ˢ kindSet (kind c) := by
  match n, c with
  | n, .inl (j, b) => exact image_prod_const _ _ _
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | d + 1, .inr j => exact edgeMap_image_ball d j

theorem prodMap_image_closedBall {n : ℕ} (c : ProdCell A n) :
    prodMap A n c '' closedBall 0 1 =
      RelCWComplex.closedCell (base c).1 (base c).2 ×ˢ kindClosed (kind c) := by
  match n, c with
  | n, .inl (j, b) => exact image_prod_const _ _ _
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | d + 1, .inr j => exact edgeMap_image_closedBall d j

theorem disjoint_kindSet {n m : ℕ} (c : ProdCell A n) (c' : ProdCell A m) (hb : base c = base c')
    (hne : (⟨n, c⟩ : Σ n, ProdCell A n) ≠ ⟨m, c'⟩) : Disjoint (kindSet (kind c)) (kindSet (kind c')) := by
  match n, c, m, c' with
  | 0, .inr e, _, _ => exact PEmpty.elim (e : PEmpty)
  | _, _, 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | n, .inl (j, b), m, .inl (j', b') =>
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hb
    cases eq_of_heq h
    have hbb : b ≠ b' := fun h => hne (by rw [h])
    simp only [kind, kindSet, disjoint_singleton]
    cases b <;> cases b' <;> simp_all [endpt]
  | n, .inl (j, b), m + 1, .inr j' =>
    simp only [kind, kindSet, disjoint_singleton_left, openI, mem_ofPred_eq]
    cases b <;> simp [endpt]
  | n + 1, .inr j, m, .inl (j', b') =>
    simp only [kind, kindSet, disjoint_singleton_right, openI, mem_ofPred_eq]
    cases b' <;> simp [endpt]
  | n + 1, .inr j, m + 1, .inr j' =>
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 hb
    cases eq_of_heq h
    exact absurd rfl hne

theorem prodMap_continuousOn (n : ℕ) (c : ProdCell A n) :
    ContinuousOn (prodMap A n c) (closedBall 0 1) := by
  match n, c with
  | n, .inl (j, b) =>
    exact (RelCWComplex.continuousOn n j).prodMk continuousOn_const
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | d + 1, .inr j =>
    refine ((RelCWComplex.continuousOn d j).comp continuous_id.finTail.continuousOn
      fun y hy => ((mem_closedBall_succ y).1 hy).2).prodMk ?_
    exact (continuous_toI.comp (continuous_apply 0)).continuousOn

theorem prodMap_continuousOn_symm (n : ℕ) (c : ProdCell A n) :
    ContinuousOn (prodMap A n c).symm (prodMap A n c).target := by
  match n, c with
  | n, .inl (j, b) =>
    exact (RelCWComplex.continuousOn_symm n j).comp continuousOn_fst
      fun p hp => by rw [← openCell_eq_target]; exact hp.1
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | d + 1, .inr j =>
    refine ContinuousOn.finCons ?_ ?_
    · exact (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const |>.continuousOn
    · exact (RelCWComplex.continuousOn_symm d j).comp continuousOn_fst
        fun p hp => (Set.ext_iff.1 (openCell_eq_target (A := A) d j) p.1).1 hp.1

theorem prodMap_pairwiseDisjoint : (univ : Set (Σ n, ProdCell A n)).PairwiseDisjoint
    (fun c => prodMap A c.1 c.2 '' ball 0 1) := by
  rintro ⟨n, c⟩ - ⟨m, c'⟩ - hne
  simp only [Function.onFun, prodMap_image_ball]
  by_cases hb : base c = base c'
  · exact disjoint_prod.2 (Or.inr (disjoint_kindSet c c' hb hne))
  · exact disjoint_prod.2 (Or.inl (RelCWComplex.pairwiseDisjoint (C := A) (mem_univ _)
      (mem_univ _) hb))

theorem prodMap_mapsTo (n : ℕ) (c : ProdCell A n) : ∃ J : Π m, Finset (ProdCell A m),
    MapsTo (prodMap A n c) (sphere 0 1) (⋃ (m < n) (j ∈ J m), prodMap A m j '' closedBall 0 1) := by
  simp_rw [mapsTo_iff_image_subset]
  match n, c with
  | 0, .inr e => exact PEmpty.elim (e : PEmpty)
  | n, .inl (j, b) =>
    obtain ⟨J, hJ⟩ := CWComplex.mapsTo n j
    refine exists_finset_of_finite _ n
      ((fun c : Σ m, RelCWComplex.cell A m => (⟨c.1, .inl (c.2, b)⟩ : Σ m, ProdCell A m)) '' ↑((Finset.range n).sigma J))
      ((Finset.finite_toSet _).image _) ?_ ?_
    · rintro _ ⟨c, hc, rfl⟩
      exact Finset.mem_range.1 (Finset.mem_sigma.1 hc).1
    · rintro _ ⟨y, hy, rfl⟩
      have := hJ hy
      simp only [mem_iUnion, exists_prop] at this
      obtain ⟨m, hm, j', hj', hx⟩ := this
      refine mem_iUnion₂.2 ⟨⟨m, .inl (j', b)⟩, ⟨⟨m, j'⟩, ?_, rfl⟩, ?_⟩
      · simp [hm, hj']
      · rw [prodMap_image_closedBall]
        exact ⟨hx, rfl⟩
  | d + 1, .inr j =>
    obtain ⟨J, hJ⟩ := CWComplex.mapsTo d j
    refine exists_finset_of_finite _ (d + 1)
      ({⟨d, .inl (j, false)⟩, ⟨d, .inl (j, true)⟩} ∪
        (fun c : Σ m, RelCWComplex.cell A m => (⟨c.1 + 1, .inr c.2⟩ : Σ m, ProdCell A m)) '' ↑((Finset.range d).sigma J))
      (((finite_singleton _).insert _).union ((Finset.finite_toSet _).image _)) ?_ ?_
    · rintro _ (hc | ⟨c, hc, rfl⟩)
      · rcases hc with rfl | rfl <;> exact Nat.lt_succ_self d
      · exact Nat.succ_lt_succ (Finset.mem_range.1 (Finset.mem_sigma.1 hc).1)
    · intro p hp
      rcases edgeMap_image_sphere_subset d j hp with ⟨⟨z, hz, hzx⟩, -⟩ | ⟨hx, ht⟩
      · have := hJ hz
        simp only [mem_iUnion, exists_prop] at this
        obtain ⟨m, hm, j', hj', hx⟩ := this
        refine mem_iUnion₂.2 ⟨⟨m + 1, .inr j'⟩, Or.inr ⟨⟨m, j'⟩, ?_, rfl⟩, ?_⟩
        · simp [hm, hj']
        · rw [prodMap_image_closedBall]
          exact ⟨hzx ▸ hx, mem_univ _⟩
      · rcases ht with ht | ht
        · refine mem_iUnion₂.2 ⟨⟨d, .inl (j, false)⟩, Or.inl (Or.inl rfl), ?_⟩
          rw [prodMap_image_closedBall]
          exact ⟨hx, ht⟩
        · refine mem_iUnion₂.2 ⟨⟨d, .inl (j, true)⟩, Or.inl (Or.inr rfl), ?_⟩
          rw [prodMap_image_closedBall]
          exact ⟨hx, ht⟩

theorem prodMap_union :
    ⋃ (n : ℕ) (c : ProdCell A n), prodMap A n c '' closedBall 0 1 = A ×ˢ (univ : Set I) := by
  apply subset_antisymm
  · refine iUnion₂_subset fun n c => ?_
    rw [prodMap_image_closedBall]
    exact prod_mono (RelCWComplex.closedCell_subset_complex _ _) (subset_univ _)
  · rintro ⟨x, t⟩ ⟨hx, -⟩
    rw [← CWComplex.union (C := A)] at hx
    obtain ⟨d, j, hx⟩ : ∃ d j, x ∈ RelCWComplex.closedCell (C := A) d j := by
      simpa only [mem_iUnion] using hx
    refine mem_iUnion₂.2 ⟨d + 1, .inr j, ?_⟩
    rw [prodMap_image_closedBall]
    exact ⟨hx, mem_univ _⟩

/-! ### Weak topology -/

variable (A) in
/-- The disjoint union of the closed cells of `A`. -/
abbrev CellSum := Σ c : (Σ m, RelCWComplex.cell A m), closedBall (0 : Fin c.1 → ℝ) 1

variable (A) in
/-- The characteristic map of `A` on the disjoint union of its closed cells. -/
def cellQuot (p : CellSum A) : A :=
  ⟨RelCWComplex.map p.1.1 p.1.2 p.2,
    RelCWComplex.closedCell_subset_complex _ _ (mem_image_of_mem _ p.2.2)⟩

theorem continuous_cellQuot : Continuous (cellQuot A) :=
  continuous_sigma fun c => (RelCWComplex.continuousOn c.1 c.2).domRestrict.subtype_mk _

variable [T2Space X]

/-- The weak topology: `A` is the quotient of the disjoint union of its closed cells. -/
theorem isQuotientMap_cellQuot : IsQuotientMap (cellQuot A) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨?_, fun T => ⟨fun hT => hT.preimage continuous_cellQuot, fun hT => ?_⟩⟩
  · rintro ⟨x, hx⟩
    rw [← CWComplex.union (C := A)] at hx
    obtain ⟨n, j, y, hy, rfl⟩ : ∃ n j, x ∈ RelCWComplex.closedCell (C := A) n j := by
      simpa only [mem_iUnion] using hx
    exact ⟨⟨⟨n, j⟩, ⟨y, hy⟩⟩, rfl⟩
  · have key : IsClosed (Subtype.val '' T : Set X) := by
      refine (CWComplex.closed A _ (Subtype.coe_image_subset _ _)).2 fun n j => ?_
      let K : Set (Fin n → ℝ) :=
        Subtype.val '' ((fun y => (⟨⟨n, j⟩, y⟩ : CellSum A)) ⁻¹' (cellQuot A ⁻¹' T))
      have hK : IsCompact K :=
        (isCompact_closedBall 0 1).of_isClosed_subset
          (isClosed_closedBall.isClosedMap_subtype_val _ (isClosed_sigma_iff.1 hT _))
          (Subtype.coe_image_subset _ _)
      have hKT : Subtype.val '' T ∩ RelCWComplex.closedCell n j = RelCWComplex.map n j '' K := by
        ext x
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, y, hy, hyx⟩
          refine ⟨y, ⟨⟨y, hy⟩, ?_, rfl⟩, hyx⟩
          change cellQuot A ⟨⟨n, j⟩, ⟨y, hy⟩⟩ ∈ T
          convert ha
          exact Subtype.ext hyx
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact ⟨⟨_, hy, rfl⟩, y.1, y.2, rfl⟩
      rw [hKT]
      exact (hK.image_of_continuousOn ((RelCWComplex.continuousOn n j).mono
        (Subtype.coe_image_subset _ _))).isClosed
    have := key.preimage (continuous_subtype_val (p := (· ∈ A)))
    rwa [preimage_image_eq _ Subtype.val_injective] at this

/-- The weak topology of `A × I`: closedness is tested on the closed cells `e × I`. -/
theorem isClosed_of_inter_closedCell_prod {S : Set (X × I)} (hS : S ⊆ A ×ˢ univ)
    (h : ∀ n (j : RelCWComplex.cell A n), IsClosed (S ∩ RelCWComplex.closedCell n j ×ˢ univ)) :
    IsClosed S := by
  let e := Homeomorph.sigmaProdDistrib (Y := I)
    (X := fun c : (Σ m, RelCWComplex.cell A m) => closedBall (0 : Fin c.1 → ℝ) 1)
  let Q := Prod.map (cellQuot A) id ∘ e.symm
  have hQ : IsQuotientMap Q :=
    (isQuotientMap_prodMap_id isQuotientMap_cellQuot).comp e.symm.isQuotientMap
  let S' : Set (A × I) := {p | (p.1.1, p.2) ∈ S}
  have hS' : IsClosed S' := by
    refine ((isQuotientMap_iff_isClosed.1 hQ).2 S').2 ?_
    rw [isClosed_sigma_iff]
    intro c
    have hc : Continuous fun p : closedBall (0 : Fin c.1 → ℝ) 1 × I =>
        (RelCWComplex.map c.1 c.2 p.1, p.2) :=
      ((RelCWComplex.continuousOn c.1 c.2).domRestrict.comp continuous_fst).prodMk continuous_snd
    have hpre : Sigma.mk c ⁻¹' (Q ⁻¹' S') = (fun p : closedBall (0 : Fin c.1 → ℝ) 1 × I =>
        (RelCWComplex.map c.1 c.2 p.1, p.2)) ⁻¹' (S ∩ RelCWComplex.closedCell c.1 c.2 ×ˢ univ) := by
      ext ⟨y, t⟩
      change (RelCWComplex.map c.1 c.2 y, t) ∈ S ↔ _
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_univ, and_true, iff_self_and]
      exact fun _ => mem_image_of_mem _ y.2
    rw [hpre]
    exact (h _ _).preimage hc
  have hemb : IsClosedEmbedding (fun p : A × I => (p.1.1, p.2)) :=
    (RelCWComplex.isClosed (C := A)).isClosedEmbedding_subtypeVal.prodMap IsClosedEmbedding.id
  have hSS : S = (fun p : A × I => (p.1.1, p.2)) '' S' := by
    ext ⟨x, t⟩
    constructor
    · intro hx
      exact ⟨(⟨x, (hS hx).1⟩, t), hx, rfl⟩
    · rintro ⟨⟨a, t'⟩, h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h
  rw [hSS]
  exact hemb.isClosedMap _ hS'

theorem prodMap_closed (S : Set (X × I)) (hS : S ⊆ A ×ˢ univ)
    (h : ∀ n (c : ProdCell A n), IsClosed (S ∩ prodMap A n c '' closedBall 0 1)) : IsClosed S := by
  refine isClosed_of_inter_closedCell_prod hS fun d j => ?_
  have := h (d + 1) (.inr j)
  rwa [prodMap_image_closedBall] at this

variable (A) in
/-- **The product-cell CW structure on `A × I`.** -/
instance instCWComplexProd : CWComplex (A ×ˢ (univ : Set I)) where
  cell := ProdCell A
  map := prodMap A
  source_eq n c := by
    match n, c with
    | n, .inl (j, b) => rfl
    | 0, .inr e => exact PEmpty.elim (e : PEmpty)
    | d + 1, .inr j => rfl
  continuousOn := prodMap_continuousOn
  continuousOn_symm := prodMap_continuousOn_symm
  pairwiseDisjoint' := prodMap_pairwiseDisjoint
  mapsTo' := prodMap_mapsTo
  closed' := prodMap_closed
  union' := prodMap_union

end Cells

/-! ### Cells of the product structure -/

section Product

variable {X : Type u} [TopologicalSpace X] [T2Space X] {A : Set X} [CWComplex A]

theorem cell_prod (n : ℕ) : RelCWComplex.cell (A ×ˢ (univ : Set I)) n = ProdCell A n := rfl

theorem map_prod (n : ℕ) (c : ProdCell A n) :
    RelCWComplex.map (C := A ×ˢ (univ : Set I)) n c = prodMap A n c := rfl

theorem map_prod_inl_apply (n : ℕ) (j : RelCWComplex.cell A n) (b : Bool) (y : Fin n → ℝ) :
    RelCWComplex.map (C := A ×ˢ (univ : Set I)) n (Sum.inl (j, b) : ProdCell A n) y =
      (RelCWComplex.map n j y, endpt b) := rfl

theorem map_prod_inr_apply (d : ℕ) (j : RelCWComplex.cell A d) (y : Fin (d + 1) → ℝ) :
    RelCWComplex.map (C := A ×ˢ (univ : Set I)) (d + 1) (Sum.inr j : ProdCell A (d + 1)) y =
      (RelCWComplex.map d j (Fin.tail y), toI (y 0)) := rfl

theorem openCell_prod {n : ℕ} (c : ProdCell A n) :
    RelCWComplex.openCell (C := A ×ˢ (univ : Set I)) n c =
      RelCWComplex.openCell (base c).1 (base c).2 ×ˢ kindSet (kind c) :=
  prodMap_image_ball c

theorem closedCell_prod {n : ℕ} (c : ProdCell A n) :
    RelCWComplex.closedCell (C := A ×ˢ (univ : Set I)) n c =
      RelCWComplex.closedCell (base c).1 (base c).2 ×ˢ kindClosed (kind c) :=
  prodMap_image_closedBall c

theorem openCell_prod_inl (n : ℕ) (j : RelCWComplex.cell A n) (b : Bool) :
    RelCWComplex.openCell (C := A ×ˢ (univ : Set I)) n (Sum.inl (j, b) : ProdCell A n) =
      RelCWComplex.openCell n j ×ˢ {endpt b} :=
  openCell_prod _

theorem closedCell_prod_inl (n : ℕ) (j : RelCWComplex.cell A n) (b : Bool) :
    RelCWComplex.closedCell (C := A ×ˢ (univ : Set I)) n (Sum.inl (j, b) : ProdCell A n) =
      RelCWComplex.closedCell n j ×ˢ {endpt b} :=
  closedCell_prod _

theorem openCell_prod_inr (d : ℕ) (j : RelCWComplex.cell A d) :
    RelCWComplex.openCell (C := A ×ˢ (univ : Set I)) (d + 1) (Sum.inr j : ProdCell A (d + 1)) =
      RelCWComplex.openCell d j ×ˢ openI :=
  openCell_prod (A := A) (n := d + 1) (.inr j)

theorem closedCell_prod_inr (d : ℕ) (j : RelCWComplex.cell A d) :
    RelCWComplex.closedCell (C := A ×ˢ (univ : Set I)) (d + 1) (Sum.inr j : ProdCell A (d + 1)) =
      RelCWComplex.closedCell d j ×ˢ univ :=
  closedCell_prod (A := A) (n := d + 1) (.inr j)

/-- Every product open cell is `e × e` for a cell `e` of `A` and an open cell `e` of `I`, and
every such product occurs. -/
theorem exists_openCell_prod_iff (R : (Σ m, RelCWComplex.cell A m) → Option Bool → Prop)
    (p : X × I) :
    (∃ n, ∃ c : ProdCell A n, R (base c) (kind c) ∧
      p ∈ RelCWComplex.openCell (C := A ×ˢ (univ : Set I)) n c) ↔
      ∃ e k, R e k ∧ p ∈ RelCWComplex.openCell e.1 e.2 ×ˢ kindSet k := by
  constructor
  · rintro ⟨n, c, hR, hp⟩
    rw [openCell_prod] at hp
    exact ⟨_, _, hR, hp⟩
  · rintro ⟨⟨m, j⟩, k, hR, hp⟩
    cases k with
    | some b => exact ⟨m, .inl (j, b), hR, by rw [openCell_prod]; exact hp⟩
    | none => exact ⟨m + 1, .inr j, hR, by rw [openCell_prod]; exact hp⟩

theorem iUnion_kindSet : ⋃ k, kindSet k = univ := by
  refine eq_univ_of_forall fun t => mem_iUnion.2 ?_
  by_cases h0 : (t : ℝ) = 0
  · exact ⟨some false, Subtype.ext h0⟩
  by_cases h1 : (t : ℝ) = 1
  · exact ⟨some true, Subtype.ext h1⟩
  exact ⟨none, lt_of_le_of_ne t.2.1 (Ne.symm h0), lt_of_le_of_ne t.2.2 h1⟩

omit [T2Space X] in
theorem mem_complex_iff (x : X) : x ∈ A ↔ ∃ e : Σ m, RelCWComplex.cell A m,
    x ∈ RelCWComplex.openCell e.1 e.2 := by
  constructor
  · intro hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := A)] at hx
    simpa only [mem_iUnion, Sigma.exists] using hx
  · rintro ⟨⟨m, j⟩, hx⟩
    exact RelCWComplex.openCell_subset_complex m j hx

theorem mem_subcomplex_iff (E : CWComplex.Subcomplex A) (x : X) :
    x ∈ (E : Set X) ↔ ∃ e : Σ m, RelCWComplex.cell A m, e.2 ∈ E.I e.1 ∧
      x ∈ RelCWComplex.openCell e.1 e.2 := by
  constructor
  · intro hx
    rw [← CWComplex.Subcomplex.union (E := E)] at hx
    simpa only [mem_iUnion, Sigma.exists, Subtype.exists, exists_prop] using hx
  · rintro ⟨⟨m, j⟩, hj, hx⟩
    exact CWComplex.Subcomplex.openCell_subset_of_mem E hj hx

variable (A) in
/-- A subcomplex of `A × I` spanned by the product cells `e × e` satisfying `R`. -/
def prodSubcomplex (R : (Σ m, RelCWComplex.cell A m) → Option Bool → Prop) (E : Set (X × I))
    (hE : ∀ p, p ∈ E ↔ ∃ e k, R e k ∧ p ∈ RelCWComplex.openCell e.1 e.2 ×ˢ kindSet k)
    (hcl : ∀ e k, R e k → RelCWComplex.closedCell e.1 e.2 ×ˢ kindClosed k ⊆ E) :
    CWComplex.Subcomplex (A ×ˢ (univ : Set I)) :=
  CWComplex.Subcomplex.mk' _ E (fun n => {c | R (base c) (kind c)})
    (fun n c => by rw [closedCell_prod]; exact hcl _ _ c.2)
    (by
      ext p
      rw [hE, ← exists_openCell_prod_iff]
      simp only [mem_iUnion, Subtype.exists, mem_ofPred_eq, exists_prop]
      exact Iff.rfl)

theorem coe_prodSubcomplex (R : (Σ m, RelCWComplex.cell A m) → Option Bool → Prop)
    (E : Set (X × I)) (hE) (hcl) : (prodSubcomplex A R E hE hcl : Set (X × I)) = E := rfl

theorem prodSubcomplex_I (R : (Σ m, RelCWComplex.cell A m) → Option Bool → Prop)
    (E : Set (X × I)) (hE) (hcl) (n : ℕ) :
    (prodSubcomplex A R E hE hcl).I n = {c | R (base c) (kind c)} := rfl

variable (A) in
/-- The bottom `A × {0}`, spanned by the cells `e × {0}`. -/
def bottomSubcomplex : CWComplex.Subcomplex (A ×ˢ (univ : Set I)) :=
  prodSubcomplex A (fun _ k => k = some false) (A ×ˢ {0})
    (fun ⟨x, t⟩ => by
      simp only [mem_prod, mem_complex_iff, mem_singleton_iff]
      constructor
      · rintro ⟨⟨e, hx⟩, rfl⟩; exact ⟨e, _, rfl, hx, rfl⟩
      · rintro ⟨e, _, rfl, hx, ht⟩; exact ⟨⟨e, hx⟩, ht⟩)
    (by
      rintro e _ rfl
      exact prod_mono (RelCWComplex.closedCell_subset_complex _ _) subset_rfl)

variable (A) in
/-- The ends `A × ∂I`, spanned by the cells `e × {0}` and `e × {1}`. -/
def endsSubcomplex : CWComplex.Subcomplex (A ×ˢ (univ : Set I)) :=
  prodSubcomplex A (fun _ k => k.isSome) (A ×ˢ {0, 1})
    (fun ⟨x, t⟩ => by
      simp only [mem_prod, mem_complex_iff]
      constructor
      · rintro ⟨⟨e, hx⟩, rfl | rfl⟩
        · exact ⟨e, some false, rfl, hx, rfl⟩
        · exact ⟨e, some true, rfl, hx, rfl⟩
      · rintro ⟨e, (_ | b), hk, hx, ht⟩
        · exact absurd hk (by simp)
        · refine ⟨⟨e, hx⟩, ?_⟩
          cases b
          · exact Or.inl ht
          · exact Or.inr ht)
    (by
      rintro e (_ | b) hk
      · exact absurd hk (by simp)
      · refine prod_mono (RelCWComplex.closedCell_subset_complex _ _) ?_
        cases b
        · exact singleton_subset_iff.2 (mem_insert _ _)
        · exact singleton_subset_iff.2 (mem_insert_of_mem _ rfl))

theorem coe_bottomSubcomplex : (bottomSubcomplex A : Set (X × I)) = A ×ˢ {0} := rfl

theorem coe_endsSubcomplex : (endsSubcomplex A : Set (X × I)) = A ×ˢ {0, 1} := rfl

end Product

/-! ### CW pairs and the double mapping cylinder -/

section Pair

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {B : Set Y} [CWComplex B]

/-- For a CW pair `(B, A)`, `A × I` is a subcomplex of `B × I`. -/
def prodSubcomplexOf (E : CWComplex.Subcomplex B) : CWComplex.Subcomplex (B ×ˢ (univ : Set I)) :=
  prodSubcomplex B (fun e _ => e.2 ∈ E.I e.1) ((E : Set Y) ×ˢ univ)
    (fun ⟨x, t⟩ => by
      simp only [mem_prod, mem_univ, and_true]
      rw [mem_subcomplex_iff E]
      constructor
      · rintro ⟨e, he, hx⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_kindSet ▸ mem_univ t)
        exact ⟨e, k, he, hx, hk⟩
      · rintro ⟨e, k, he, hx, -⟩; exact ⟨e, he, hx⟩)
    (fun e _ he => prod_mono (CWComplex.Subcomplex.closedCell_subset_of_mem E he) (subset_univ _))

theorem coe_prodSubcomplexOf (E : CWComplex.Subcomplex B) :
    (prodSubcomplexOf E : Set (Y × I)) = (E : Set Y) ×ˢ univ := rfl

end Pair

/-! ### The cylinder is the quotient pushout -/

section Pushout


variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {B : Set Y} [CWComplex B]

/-- The cylinder `A × I` as a type. -/
abbrev ACyl (E : CWComplex.Subcomplex B) : Type u := ↥(E : Set Y) × I

end Pushout

end StableAdams.ArithmeticFractureSquare.CWCylinder
