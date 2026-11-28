module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# CGWH finite products of CW complexes

For a finite family `Y : ι → Type u` of Hausdorff spaces, each with a CW structure on the whole
space (`CWComplex (univ : Set (Y j))`), with no finiteness, countability or local-finiteness
condition, the kification `P = KSpace (∀ j, Y j)` of the product (the CGWH product) carries the
product CW structure `cwComplex`:

* the `n`-cells (`PCell Y n`) are the tuples of cells `t j` of the factors whose dimensions sum
  to `n`; the characteristic map (`pmap`) is the product of the characteristic disks of the
  factors, identified with the `n`-disk by an explicit max-norm coordinate isometry
  (`diskIso`, `pmap_apply`);
* open cells are products of open cells (`mem_openCell_iff`);
* `P` is Hausdorff (`t2Space`); products of subcomplexes are subcomplexes (`prodSubcomplex`,
  `coe_prodSubcomplex`).

The weak topology is proved through compact supports: a compact subset of a CW complex meets
only finitely many open cells (`finite_setOf_nonempty_inter_openCell_of_isCompact`, adapted from
Tau Ceti `da4d8dc`, `TauCeti/Topology/CWComplex/Classical/CompactSupport.lean`), so the image of a
compact Hausdorff test space lies in finitely many closed product cells.  Nothing here asserts that
the ordinary product topology is the weak topology.
-/

open Metric Set Topology Topology.RelCWComplex

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

/-! ### Compact supports (adapted from Tau Ceti `CompactSupport.lean`) -/

section TauPort

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D S : Set X} [RelCWComplex C D]

/-- Adapted from `TauCeti.isClosed_of_finite_inter_openCell`. -/
lemma isClosed_of_finite_inter_openCell (hSC : S ⊆ C) (hSD : Disjoint S D)
    (hS : ∀ n (i : cell C n), (S ∩ openCell n i).Finite) : IsClosed S := by
  refine isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell hSC ?_
    (fun n _ i ↦ Or.inl (hS n i).isClosed)
  simpa only [Set.disjoint_iff_inter_eq_empty.1 hSD] using isClosed_empty

/-- Adapted from `TauCeti.isDiscrete_of_finite_inter_openCell`. -/
lemma isDiscrete_of_finite_inter_openCell (hSC : S ⊆ C) (hSD : Disjoint S D)
    (hS : ∀ n (i : cell C n), (S ∩ openCell n i).Finite) : IsDiscrete S := by
  refine isDiscrete_iff_forall_mem_exists_isClosed.2 fun T hTS ↦ ?_
  exact ⟨T, isClosed_of_finite_inter_openCell (hTS.trans hSC) (hSD.mono_left hTS)
    (fun n i ↦ (hS n i).subset (inter_subset_inter_left _ hTS)),
    inter_eq_left.2 hTS⟩

/-- Adapted from `TauCeti.finite_setOf_nonempty_inter_openCell_of_isCompact`: a compact subset meets
only finitely many open cells. -/
theorem finite_setOf_nonempty_inter_openCell_of_isCompact {K : Set X} (hK : IsCompact K) :
    {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}.Finite := by
  classical
  let A := {a : Σ n, cell C n | (K ∩ openCell a.1 a.2).Nonempty}
  choose x hx using fun a : A ↦ a.2
  have hxK (a : A) : x a ∈ K := (hx a).1
  have hxO (a : A) : x a ∈ openCell a.1.1 a.1.2 := (hx a).2
  have hxinj : Function.Injective x := by
    intro a b hab
    by_contra h
    exact (disjoint_openCell_of_ne (Subtype.val_injective.ne h)).ne_of_mem
      (hxO a) (hxO b) hab
  have hSD : Disjoint (range x) D := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ hxD
    exact Set.disjoint_left.1 (disjointBase a.1.1 a.1.2) (hxO a) hxD
  have hS (n : ℕ) (i : cell C n) : (range x ∩ openCell n i).Finite := by
    by_cases h : (K ∩ openCell n i).Nonempty
    · let a : A := ⟨⟨n, i⟩, h⟩
      refine (finite_singleton (x a)).subset ?_
      rintro y ⟨⟨b, rfl⟩, hbi⟩
      have hba : b = a := by
        apply Subtype.ext
        by_contra hne
        exact Set.disjoint_left.1 (disjoint_openCell_of_ne hne) (hxO b) hbi
      simp only [hba, mem_singleton_iff]
    · refine finite_empty.subset ?_
      rintro y ⟨⟨a, rfl⟩, hai⟩
      exact (h ⟨x a, hxK a, hai⟩).elim
  have hSC : range x ⊆ C := by
    rintro _ ⟨a, rfl⟩
    exact openCell_subset_complex _ _ (hxO a)
  have hclosed := isClosed_of_finite_inter_openCell hSC hSD hS
  have hdiscrete := isDiscrete_of_finite_inter_openCell hSC hSD hS
  have hcompact : IsCompact (range x) :=
    hK.of_isClosed_subset hclosed (by rintro _ ⟨a, rfl⟩; exact hxK a)
  have : Finite A := (Set.finite_range_iff hxinj).1 (hcompact.finite hdiscrete)
  exact Set.toFinite A

end TauPort

/-! ### Max-norm coordinates on product disks -/

section Disk

variable {ι : Type v} [Fintype ι]

/-- Currying a sigma-indexed real tuple is an isometry of sup metrics. -/
def curryIso (m : ι → ℕ) : ((Σ j, Fin (m j)) → ℝ) ≃ᵢ (∀ j, Fin (m j) → ℝ) where
  toEquiv := Equiv.piCurry fun j (_ : Fin (m j)) => ℝ
  isometry_toFun := by
    refine Isometry.of_dist_eq fun f g => ?_
    classical
    apply le_antisymm
    · refine (dist_pi_le_iff dist_nonneg).2 fun j => (dist_pi_le_iff dist_nonneg).2 fun i => ?_
      exact dist_le_pi_dist f g ⟨j, i⟩
    · refine (dist_pi_le_iff dist_nonneg).2 fun p => ?_
      exact (dist_le_pi_dist (fun i => f ⟨p.1, i⟩) (fun i => g ⟨p.1, i⟩) p.2).trans
        (dist_le_pi_dist (Equiv.piCurry (fun j (_ : Fin (m j)) => ℝ) f)
          (Equiv.piCurry (fun j (_ : Fin (m j)) => ℝ) g) p.1)

@[simp] lemma curryIso_apply (m : ι → ℕ) (f : (Σ j, Fin (m j)) → ℝ) (j : ι) (i : Fin (m j)) :
    curryIso m f j i = f ⟨j, i⟩ := rfl

/-- The max-norm coordinate isometry `(Fin n → ℝ) ≃ᵢ ∀ j, Fin (m j) → ℝ` for `∑ m = n`. -/
def diskIso {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) : (Fin n → ℝ) ≃ᵢ (∀ j, Fin (m j) → ℝ) :=
  (IsometryEquiv.piCongrLeft (Y := fun _ : (Σ j, Fin (m j)) => ℝ)
      (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, h])).symm).trans (curryIso m)

lemma diskIso_zero {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) : diskIso m h 0 = 0 := by
  ext j i
  simp [diskIso, IsometryEquiv.piCongrLeft]

lemma diskIso_image_ball {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) :
    diskIso m h '' ball 0 1 = univ.pi fun _ => ball 0 1 := by
  rw [IsometryEquiv.image_ball, diskIso_zero, ball_pi _ one_pos]
  rfl

lemma diskIso_image_closedBall {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) :
    diskIso m h '' closedBall 0 1 = univ.pi fun _ => closedBall 0 1 := by
  rw [IsometryEquiv.image_closedBall, diskIso_zero, closedBall_pi _ zero_le_one]
  rfl

/-- The unit sphere of a product of disks: all factors in the closed disk, one on its sphere. -/
lemma mem_sphere_pi_iff (m : ι → ℕ) (y : ∀ j, Fin (m j) → ℝ) :
    y ∈ Metric.sphere (0 : ∀ j, Fin (m j) → ℝ) 1 ↔
      (∀ j, y j ∈ closedBall (0 : Fin (m j) → ℝ) 1) ∧ ∃ j, y j ∈ Metric.sphere (0 : Fin (m j) → ℝ) 1 := by
  simp only [mem_sphere_zero_iff_norm, mem_closedBall_zero_iff]
  constructor
  · intro hy
    refine ⟨fun j => hy ▸ norm_le_pi_norm y j, ?_⟩
    by_contra hne
    push Not at hne
    have : ‖y‖ < 1 := (pi_norm_lt_iff one_pos).2 fun j =>
      lt_of_le_of_ne (hy ▸ norm_le_pi_norm y j) (hne j)
    exact this.ne hy
  · rintro ⟨hle, j, hj⟩
    exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 hle) (hj ▸ norm_le_pi_norm y j)

lemma diskIso_mem_sphere {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) (x : Fin n → ℝ) :
    x ∈ Metric.sphere 0 1 ↔ diskIso m h x ∈ Metric.sphere 0 1 := by
  rw [mem_sphere, mem_sphere, ← diskIso_zero m h, IsometryEquiv.dist_eq]

end Disk

/-! ### Kification tools -/

section KTools

/-- Closedness in the kification is tested on compact Hausdorff probes. -/
lemma isClosed_kSpace {X : Type u} [TopologicalSpace X] (A : Set (KSpace X))
    (h : ∀ (S : CompHaus.{u}) (g : C(S, X)), IsClosed (g ⁻¹' A)) : IsClosed A := by
  let F : (Σ (i : (T : CompHaus.{u}) × C(T, X)), i.fst) → KSpace X := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  change IsClosed[TopologicalSpace.coinduced F inferInstance] A
  rw [isClosed_coinduced, isClosed_sigma_iff]
  rintro ⟨S, g⟩
  exact h S g

/-- A compact Hausdorff probe is continuous into the kification. -/
lemma continuous_toKSpace_compHaus' {X : Type u} [TopologicalSpace X] (S : CompHaus.{u})
    (f : C(S, X)) : @Continuous S (KSpace X) _ _ f := by
  let F : (Σ (i : (T : CompHaus.{u}) × C(T, X)), i.fst) → KSpace X := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  have h1 : Continuous F := continuous_coinduced_rng
  exact h1.comp (continuous_sigmaMk (σ := fun i : (T : CompHaus.{u}) × C(T, X) => i.fst)
    (i := ⟨S, f⟩))

/-- Continuity on a compact subset of a finite-dimensional real space passes to the
kification. -/
lemma continuousOn_toKSpace {n : ℕ} {X : Type u} [TopologicalSpace X] {s : Set (Fin n → ℝ)}
    (hs : IsCompact s) {f : (Fin n → ℝ) → X} (hf : ContinuousOn f s) :
    @ContinuousOn (Fin n → ℝ) (KSpace X) _ _ f s := by
  let g : (Fin n → ℝ) → KSpace X := f
  show ContinuousOn g s
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  have : CompactSpace s := isCompact_iff_compactSpace.1 hs
  let S : CompHaus.{u} := CompHaus.of (ULift.{u} s)
  have h := continuous_toKSpace_compHaus' S ⟨s.domRestrict f ∘ ULift.down,
    hf.comp continuous_uliftDown⟩
  exact h.comp continuous_uliftUp

end KTools

/-! ### The product CW structure -/

section Product

variable {ι : Type v} [Fintype ι] (Y : ι → Type u) [∀ j, TopologicalSpace (Y j)]
  [∀ j, CWComplex (univ : Set (Y j))]

/-- The cells of the factor `Y j`. -/
abbrev FCell (j : ι) (m : ℕ) : Type u := RelCWComplex.cell (univ : Set (Y j)) m

/-- The `n`-cells of the product: tuples of cells of the factors with dimensions summing to
`n`. -/
abbrev PCell (n : ℕ) : Type (max u v) := {t : ∀ j, Σ m, FCell Y j m // ∑ j, (t j).1 = n}

/-- The CGWH product `k(∏ⱼ Yⱼ)`. -/
abbrev P : Type (max u v) := KSpace (∀ j, Y j)

variable {Y}

/-- The characteristic map of a product cell: the product of the characteristic maps of the
factors, after the max-norm coordinate isometry. -/
def pmapPi {n : ℕ} (c : PCell Y n) : PartialEquiv (Fin n → ℝ) (∀ j, Y j) :=
  (diskIso (fun j => (c.1 j).1) c.2).toEquiv.transPartialEquiv
    (PartialEquiv.pi fun j => RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2)

/-- The characteristic map, valued in the CGWH product. -/
def pmap {n : ℕ} (c : PCell Y n) : PartialEquiv (Fin n → ℝ) (P Y) := pmapPi c

lemma pmap_apply {n : ℕ} (c : PCell Y n) (x : Fin n → ℝ) :
    pmap c x = fun j => RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2
      (diskIso (fun j => (c.1 j).1) c.2 x j) := rfl

lemma image_pmap {n : ℕ} (c : PCell Y n) (s : Set (Fin n → ℝ)) :
    (pmap c '' s : Set (∀ j, Y j)) =
      Pi.map (fun j => RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2) ''
        (diskIso (fun j => (c.1 j).1) c.2 '' s) := by
  rw [image_image]
  rfl

/-- Open product cells are products of open cells. -/
lemma image_ball_pmap {n : ℕ} (c : PCell Y n) :
    (pmap c '' ball 0 1 : Set (∀ j, Y j)) =
      univ.pi fun j => openCell (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2 := by
  rw [image_pmap, diskIso_image_ball, piMap_image_univ_pi]
  rfl

/-- Closed product cells are products of closed cells. -/
lemma image_closedBall_pmap {n : ℕ} (c : PCell Y n) :
    (pmap c '' closedBall 0 1 : Set (∀ j, Y j)) =
      univ.pi fun j => closedCell (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2 := by
  rw [image_pmap, diskIso_image_closedBall, piMap_image_univ_pi]
  rfl

/-- The underlying tuple of a point of the CGWH product. -/
def toPi (y : P Y) : ∀ j, Y j := y

lemma mem_image_closedBall_pmap {n : ℕ} (c : PCell Y n) (y : P Y) :
    y ∈ pmap c '' closedBall 0 1 ↔
      ∀ j, toPi y j ∈ closedCell (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2 := by
  have h := Set.ext_iff.1 (image_closedBall_pmap c) y
  exact h.trans Set.mem_univ_pi

lemma diskIso_mem_closedBall {n : ℕ} (c : PCell Y n) {x : Fin n → ℝ} (hx : x ∈ closedBall 0 1)
    (j : ι) : diskIso (fun j => (c.1 j).1) c.2 x j ∈ closedBall 0 1 := by
  have := mem_image_of_mem (diskIso (fun j => (c.1 j).1) c.2) hx
  rw [diskIso_image_closedBall] at this
  exact this j (mem_univ _)

lemma sum_update_lt [DecidableEq ι] {m : ι → ℕ} (j : ι) {k : ℕ} (hk : k < m j) :
    ∑ j', Function.update m j k j' < ∑ j', m j' := by
  refine Finset.sum_lt_sum (fun j' _ => ?_) ⟨j, Finset.mem_univ _, by simp [hk]⟩
  by_cases h : j' = j
  · subst h; simp [hk.le]
  · simp [h]

omit [Fintype ι] in
lemma fst_update [DecidableEq ι] (t : ∀ j, Σ m, FCell Y j m) (j : ι) (v : Σ m, FCell Y j m)
    (j' : ι) : (Function.update t j v j').1 = Function.update (fun j => (t j).1) j v.1 j' := by
  by_cases h : j' = j
  · subst h; simp
  · simp [h]

lemma diskIso_preimage_ball {n : ℕ} (m : ι → ℕ) (h : ∑ j, m j = n) :
    diskIso m h ⁻¹' (univ.pi fun _ => ball 0 1) = ball 0 1 := by
  rw [← diskIso_image_ball m h]
  exact (diskIso m h).injective.preimage_image _

lemma pmap_source {n : ℕ} (c : PCell Y n) : (pmap c).source = ball 0 1 := by
  show (pmapPi c).source = _
  unfold pmapPi
  simp only [Equiv.transPartialEquiv_source, PartialEquiv.pi_source, RelCWComplex.source_eq]
  exact diskIso_preimage_ball (ι := ι) (fun j => (c.1 j).1) c.2

variable [∀ j, T2Space (Y j)]

open Classical in
/-- **The product CW structure on the CGWH product `k(∏ⱼ Yⱼ)`.** -/
instance cwComplex : CWComplex (univ : Set (P Y)) where
  cell := PCell Y
  map _ c := pmap c
  source_eq n c := pmap_source c
  continuousOn n c := by
    refine continuousOn_toKSpace (X := ∀ j, Y j) (f := fun x j => RelCWComplex.map
      (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2 (diskIso (fun j => (c.1 j).1) c.2 x j))
      (isCompact_closedBall 0 1) ?_
    refine continuousOn_pi.2 fun j => ?_
    exact (RelCWComplex.continuousOn _ _).comp
      ((continuous_apply j).comp (diskIso _ c.2).continuous).continuousOn
      (fun x hx => diskIso_mem_closedBall c hx j)
  continuousOn_symm n c := by
    have hg : ContinuousOn (fun x : ∀ j, Y j => (diskIso (fun j => (c.1 j).1) c.2).symm
        (fun j => (RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2).symm (x j)))
        (univ.pi fun j => (RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2).target) := by
      refine (diskIso _ c.2).symm.continuous.comp_continuousOn (continuousOn_pi.2 fun j => ?_)
      exact (RelCWComplex.continuousOn_symm _ _).comp (continuous_apply j).continuousOn
        (fun x hx => hx j (mem_univ _))
    exact hg.comp (continuous_ofKSpace _).continuousOn (fun x hx => hx)
  pairwiseDisjoint' := by
    rintro ⟨n, c⟩ - ⟨n', c'⟩ - hne
    change Disjoint (pmap c '' ball 0 1 : Set (∀ j, Y j)) (pmap c' '' ball 0 1)
    rw [image_ball_pmap, image_ball_pmap, disjoint_univ_pi]
    by_contra h
    push Not at h
    have hj : ∀ j, c.1 j = c'.1 j := fun j => eq_of_not_disjoint_openCell (h j)
    obtain ⟨t, rfl⟩ := c
    obtain ⟨t', rfl⟩ := c'
    obtain rfl : t = t' := funext hj
    exact hne rfl
  mapsTo' n c := by
    have hI : ∀ j, ∃ I : Π m, Finset (FCell Y j m),
        MapsTo (RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2)
          (Metric.sphere 0 1) (⋃ (m < (c.1 j).1) (e ∈ I m),
            RelCWComplex.map (C := (univ : Set (Y j))) m e '' closedBall 0 1) :=
      fun j => CWComplex.mapsTo _ _
    choose I hI using hI
    let F := Σ j, Σ k : Fin (c.1 j).1, ((I j k : Set (FCell Y j k)))
    let upd : F → ∀ j', Σ m, FCell Y j' m := fun x => Function.update c.1 x.1 ⟨x.2.1, x.2.2.1⟩
    let g : ∀ m, {x : F // ∑ j', (upd x j').1 = m} → PCell Y m := fun m x => ⟨upd x.1, x.2⟩
    refine ⟨fun m => (Set.finite_range (g m)).toFinset, ?_⟩
    intro x hx
    rw [diskIso_mem_sphere _ c.2, mem_sphere_pi_iff] at hx
    obtain ⟨hle, j, hj⟩ := hx
    obtain ⟨k, hk, e, he, hmem⟩ : ∃ k < (c.1 j).1, ∃ e ∈ I j k,
        RelCWComplex.map (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2
          (diskIso (fun j => (c.1 j).1) c.2 x j) ∈
          RelCWComplex.map (C := (univ : Set (Y j))) k e '' closedBall 0 1 := by
      simpa using hI j hj
    let t' : ∀ j', Σ m, FCell Y j' m := Function.update c.1 j ⟨k, e⟩
    have hdim : ∑ j', (t' j').1 < n := by
      simp only [t', fst_update]
      exact lt_of_lt_of_eq (sum_update_lt j hk) c.2
    refine mem_iUnion₂.2 ⟨_, hdim, mem_iUnion₂.2 ⟨⟨t', rfl⟩, ?_, ?_⟩⟩
    · exact (Set.Finite.mem_toFinset _).2 ⟨⟨⟨j, ⟨k, hk⟩, ⟨e, he⟩⟩, rfl⟩, rfl⟩
    · refine (mem_image_closedBall_pmap (⟨t', rfl⟩ : PCell Y _) _).2 fun j' => ?_
      rcases eq_or_ne j' j with rfl | h
      · show _ ∈ closedCell (Function.update c.1 j' ⟨k, e⟩ j').1
          (Function.update c.1 j' ⟨k, e⟩ j').2
        rw [Function.update_self]
        exact hmem
      · show _ ∈ closedCell (Function.update c.1 j ⟨k, e⟩ j').1
          (Function.update c.1 j ⟨k, e⟩ j').2
        rw [Function.update_of_ne h]
        exact mem_image_of_mem _ (hle j')
  closed' A _ hA := by
    apply isClosed_kSpace
    intro S g
    have hK : ∀ j, IsCompact (range fun s => g s j) := fun j =>
      isCompact_range ((continuous_apply j).comp g.continuous)
    have hfin := fun j => finite_setOf_nonempty_inter_openCell_of_isCompact
      (C := (univ : Set (Y j))) (hK j)
    let T : Set (∀ j, Σ m, FCell Y j m) :=
      univ.pi fun j => {a | ((range fun s => g s j) ∩ openCell a.1 a.2).Nonempty}
    have hT : T.Finite := Set.Finite.pi hfin
    have hcover : g ⁻¹' A = ⋃ t ∈ T, g ⁻¹' (A ∩ pmap (⟨t, rfl⟩ : PCell Y _) '' closedBall 0 1) := by
      ext s
      constructor
      · intro hs
        have hex : ∀ j, ∃ a : Σ m, FCell Y j m, g s j ∈ openCell a.1 a.2 := fun j => by
          have := CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (Y j))) ▸ mem_univ (g s j)
          simpa using this
        choose a ha using hex
        refine mem_iUnion₂.2 ⟨a, fun j _ => ⟨g s j, ⟨s, rfl⟩, ha j⟩, hs, ?_⟩
        exact (mem_image_closedBall_pmap (⟨a, rfl⟩ : PCell Y _) _).2
          fun j => openCell_subset_closedCell _ _ (ha j)
      · intro hs
        obtain ⟨t, -, hs⟩ := mem_iUnion₂.1 hs
        exact hs.1
    rw [hcover]
    exact hT.isClosed_biUnion fun t _ =>
      (hA _ (⟨t, rfl⟩ : PCell Y _)).preimage (continuous_toKSpace_compHaus' S g)
  union' := by
    refine eq_univ_of_forall fun x => ?_
    have hex : ∀ j, ∃ a : Σ m, FCell Y j m, x j ∈ closedCell a.1 a.2 := fun j => by
      have := CWComplex.union (C := (univ : Set (Y j))) ▸ mem_univ (x j)
      simpa using this
    choose a ha using hex
    exact mem_iUnion₂.2 ⟨_, (⟨a, rfl⟩ : PCell Y _),
      (mem_image_closedBall_pmap (⟨a, rfl⟩ : PCell Y _) _).2 fun j => ha j⟩

/-- The CGWH product is Hausdorff. -/
instance t2Space : T2Space (P Y) :=
  T2Space.of_injective_continuous (f := toPi) Function.injective_id (continuous_ofKSpace _)

/-- The `n`-cells of the product are the tuples of cells with dimensions summing to `n`. -/
lemma cell_eq (n : ℕ) : RelCWComplex.cell (univ : Set (P Y)) n = PCell Y n := rfl

lemma map_eq {n : ℕ} (c : PCell Y n) : RelCWComplex.map (C := (univ : Set (P Y))) n c = pmap c :=
  rfl

/-- Open cells of the product are products of open cells. -/
lemma mem_openCell_iff {n : ℕ} (c : PCell Y n) (y : P Y) :
    y ∈ openCell (C := (univ : Set (P Y))) n c ↔
      ∀ j, toPi y j ∈ openCell (C := (univ : Set (Y j))) (c.1 j).1 (c.1 j).2 :=
  (Set.ext_iff.1 (image_ball_pmap c) y).trans Set.mem_univ_pi

/-- The product of subcomplexes of the factors, a subcomplex of the CGWH product. -/
def prodSubcomplex (E : ∀ j, Subcomplex (univ : Set (Y j))) :
    Subcomplex (univ : Set (P Y)) where
  carrier := toPi ⁻¹' univ.pi fun j => (E j : Set (Y j))
  I n := {c : PCell Y n | ∀ j, (c.1 j).2 ∈ (E j).I (c.1 j).1}
  closed' := (isClosed_set_pi fun j _ => (E j).closed).preimage (continuous_ofKSpace _)
  union' := by
    rw [empty_union]
    ext y
    simp only [mem_iUnion, mem_preimage, mem_univ_pi]
    constructor
    · rintro ⟨n, ⟨c, hc⟩, hy⟩ j
      rw [mem_openCell_iff] at hy
      rw [← CWComplex.Subcomplex.union (E := E j)]
      exact mem_iUnion₂.2 ⟨_, ⟨_, hc j⟩, hy j⟩
    · intro hy
      have hex : ∀ j, ∃ a : Σ m, FCell Y j m, a.2 ∈ (E j).I a.1 ∧
          toPi y j ∈ openCell (C := (univ : Set (Y j))) a.1 a.2 := by
        intro j
        have := hy j
        rw [← CWComplex.Subcomplex.union (E := E j)] at this
        obtain ⟨m, ⟨e, he⟩, hm⟩ := mem_iUnion₂.1 this
        exact ⟨⟨m, e⟩, he, hm⟩
      choose a ha hy' using hex
      exact ⟨_, ⟨⟨a, rfl⟩, ha⟩, (mem_openCell_iff (⟨a, rfl⟩ : PCell Y _) y).2 hy'⟩

/-- The product subcomplex is the product of the subcomplexes as a set. -/
lemma coe_prodSubcomplex (E : ∀ j, Subcomplex (univ : Set (Y j))) :
    (prodSubcomplex E : Set (P Y)) = toPi ⁻¹' univ.pi fun j => (E j : Set (Y j)) := rfl

end Product

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct
