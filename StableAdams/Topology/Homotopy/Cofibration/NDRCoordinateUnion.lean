module

public import StableAdams.Topology.Homotopy.Cofibration.NDRProductUnion
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact

@[expose] public section

/-!
# NDR data for finite unions of coordinate subspaces

For regular NDR data `(u, h)` on `A ⊆ X` and a finite nonempty index type `ι`, the union
`{p : ι → X | ∃ i, p i ∈ A}` of the coordinate subspaces has NDR data with zero function
`U = min_i u(p_i)`, where coordinate `i` runs the homotopy for time
`t_i = t · min(1, m_i / u_i)`, `m_i = min_{j ≠ i} u_j` (the minimum over an empty set is `1`).
These are the clocks of `ndrCoordUnitUnion`.

We also provide: weak-to-regular conversion of NDR data (`WeakNDR.toNDR`), transport along
homeomorphisms, the empty pair, and passage to the `k`-ification `StableAdams.SectionedFibrationClassification.KSpace`.
-/

open unitInterval Set Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### The union of coordinate subspaces -/

/-- The union of the coordinate subspaces `{p | p i ∈ A}`. -/
def coordUnitUnion {ι : Type*} {X : Type*} (A : Set X) : Set (ι → X) := {p | ∃ i, p i ∈ A}

section Union

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*} [TopologicalSpace X] {A : Set X}

/-- `U(p) = min_i u(p_i)`. -/
def minU [Nonempty ι] (D : NDRPair A) (p : ι → X) : I :=
  Finset.univ.inf' Finset.univ_nonempty fun j => D.u (p j)

/-- `m_i(p) = min_{j ≠ i} u(p_j)`, equal to `1` when there is no `j ≠ i`. -/
def otherMin (D : NDRPair A) (i : ι) (p : ι → X) : I :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ fun j => if j = i then 1 else D.u (p j)

omit [DecidableEq ι] in
theorem minU_le [Nonempty ι] (D : NDRPair A) (p : ι → X) (j : ι) : minU D p ≤ D.u (p j) :=
  Finset.inf'_le _ (Finset.mem_univ j)

theorem otherMin_le (D : NDRPair A) {i j : ι} (p : ι → X) (hj : j ≠ i) :
    otherMin D i p ≤ D.u (p j) := by
  have := Finset.inf'_le (fun j => if j = i then (1 : I) else D.u (p j)) (Finset.mem_univ j)
  simpa [otherMin, hj] using this

theorem le_otherMin (D : NDRPair A) {i : ι} (p : ι → X) {c : I} (hc : ∀ j, j ≠ i → c ≤ D.u (p j)) :
    c ≤ otherMin D i p := by
  refine (Finset.le_inf'_iff _ _).2 fun j _ => ?_
  by_cases hj : j = i
  · simp only [hj, ite_true]; exact unitInterval.le_one _
  · simp only [hj, ite_false]; exact hc j hj

omit [DecidableEq ι] in
theorem continuous_minU [Nonempty ι] (D : NDRPair A) : Continuous (minU (ι := ι) D) :=
  Continuous.finset_inf'_apply _ fun j _ => D.u.continuous.comp (continuous_apply j)

theorem continuous_otherMin (D : NDRPair A) (i : ι) : Continuous (otherMin (ι := ι) D i) := by
  refine Continuous.finset_inf'_apply _ fun j _ => ?_
  by_cases hj : j = i
  · simp only [hj, ite_true]; exact continuous_const
  · simp only [hj, ite_false]; exact D.u.continuous.comp (continuous_apply j)

/-- The deformation of the union NDR data: coordinate `i` runs for time
`t · min(1, m_i / u_i)`. -/
def unionH (D : NDRPair A) (q : (ι → X) × I) : ι → X :=
  fun i => D.h (q.1 i, unionClock (D.u (q.1 i)) (otherMin D i q.1) q.2)

theorem continuous_unionH (D : NDRPair A) : Continuous (unionH (ι := ι) D) := by
  refine continuous_pi fun i => ?_
  simp only [unionH, unionClock_eq_projI]
  exact continuous_rescale D.h D.u D.h_stationary (g := fun q : (ι → X) × I => q.1 i)
    (n := fun q : (ι → X) × I =>
      min ((q.2 : ℝ) * D.u (q.1 i)) ((q.2 : ℝ) * otherMin D i q.1))
    (by fun_prop)
    ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp (D.u.continuous.comp ((continuous_apply i).comp
          continuous_fst))) |>.min
      ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp ((continuous_otherMin D i).comp continuous_fst))))

/-- **The NDR data of the union of coordinate subspaces with the recorded clocks.** -/
def ndrCoordUnitUnion [Nonempty ι] (D : NDRPair A) : NDRPair (coordUnitUnion A : Set (ι → X)) where
  u := ⟨minU D, continuous_minU D⟩
  h := ⟨unionH D, continuous_unionH D⟩
  preimage_zero := by
    ext p
    simp only [ContinuousMap.coe_mk, mem_preimage, mem_singleton_iff, coordUnitUnion,
      mem_ofPred_eq]
    constructor
    · intro h0
      obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
        (fun j => D.u (p j))
      refine ⟨k, (D.u_eq_zero_iff _).1 ?_⟩
      rw [← hk]; exact h0
    · rintro ⟨k, hk⟩
      exact le_antisymm (((minU_le D p k).trans_eq ((D.u_eq_zero_iff _).2 hk))) (unitInterval.nonneg _)
  h_zero := fun p => by
    funext i
    have h0 : ∀ a b : I, unionClock a b 0 = 0 := fun a b => Subtype.ext (by simp)
    simp [unionH, h0, D.h_zero]
  h_fix := fun p hp t => by
    obtain ⟨k, hk⟩ := hp
    funext i
    change D.h (p i, _) = p i
    by_cases hi : p i ∈ A
    · exact D.h_fix _ hi _
    · have hik : k ≠ i := fun h => hi (h ▸ hk)
      have hm : otherMin D i p = 0 :=
        le_antisymm ((otherMin_le D p hik).trans_eq ((D.u_eq_zero_iff _).2 hk))
          (unitInterval.nonneg _)
      have hc : unionClock (D.u (p i)) (otherMin D i p) t = 0 := Subtype.ext (by simp [hm])
      rw [hc, D.h_zero]
  h_mem := fun p t h1 ht => by
    simp only [ContinuousMap.coe_mk] at h1 ht ⊢
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
      (fun j => D.u (p j))
    change minU D p = D.u (p k) at hk
    refine ⟨k, ?_⟩
    change D.h (p k, _) ∈ A
    rw [hk] at h1 ht
    rcases eq_or_lt_of_le (D.u (p k)).2.1 with h0 | h0
    · have hx : p k ∈ A := (D.u_eq_zero_iff _).1 (Subtype.ext h0.symm)
      rw [D.h_fix _ hx]; exact hx
    · have hle : D.u (p k) ≤ otherMin D k p :=
        le_otherMin D p fun j _ => hk ▸ minU_le D p j
      rw [unionClock_of_le h0 hle]
      exact D.h_mem _ _ h1 ht

/-- The recorded deformation formula. -/
theorem ndrCoordUnitUnion_h [Nonempty ι] (D : NDRPair A) (p : ι → X) (t : I) (i : ι) :
    (ndrCoordUnitUnion D).h (p, t) i =
      D.h (p i, unionClock (D.u (p i)) (otherMin D i p) t) := rfl

theorem ndrCoordUnitUnion_u [Nonempty ι] (D : NDRPair A) (p : ι → X) :
    (ndrCoordUnitUnion D).u p = minU D p := rfl

end Union

/-! ### Generic constructions on NDR data -/

section Generic

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- NDR data for the empty subspace. -/
def ndrEmpty (X : Type*) [TopologicalSpace X] : NDRPair (∅ : Set X) where
  u := 1
  h := ContinuousMap.fst
  preimage_zero := by ext x; simp
  h_zero := fun _ => rfl
  h_fix := fun _ h => h.elim
  h_mem := fun x _ h1 _ => absurd h1 (by simp)

/-- Transport of NDR data along a homeomorphism `e : X ≃ₜ Y`. -/
def NDRPair.transfer {A : Set X} (D : NDRPair A) (e : X ≃ₜ Y) : NDRPair (e.symm ⁻¹' A) where
  u := ⟨fun y => D.u (e.symm y), D.u.continuous.comp e.symm.continuous⟩
  h := ⟨fun q => e (D.h (e.symm q.1, q.2)), by
    have := D.h.continuous; fun_prop⟩
  preimage_zero := by
    ext y; simp only [mem_preimage, mem_singleton_iff]; exact D.u_eq_zero_iff _
  h_zero := fun y => by simp [D.h_zero]
  h_fix := fun y hy t => by
    change e (D.h (e.symm y, t)) = y
    rw [D.h_fix _ hy]; simp
  h_mem := fun y t h1 ht => by
    change e.symm (e (D.h (e.symm y, t))) ∈ A
    rw [e.symm_apply_apply]; exact D.h_mem _ _ h1 ht

/-- The weak NDR convention of the proof record: `h(x, 1) ∈ A` whenever `u x < 1`. -/
structure WeakNDR (A : Set X) where
  u : C(X, I)
  h : C(X × I, X)
  preimage_zero : u ⁻¹' {0} = A
  h_zero : ∀ x, h (x, 0) = x
  h_fix : ∀ a ∈ A, ∀ t, h (a, t) = a
  h_one : ∀ x, u x < 1 → h (x, 1) ∈ A

/-- Weak NDR data give regular NDR data, by running the homotopy at speed `1 / u`:
`h'(x, t) = h(x, min(1, t / u x))`. -/
def WeakNDR.toNDR {A : Set X} (W : WeakNDR A) : NDRPair A where
  u := W.u
  h := ⟨fun q => W.h (q.1, projI ((q.2 : ℝ) / W.u q.1)),
    continuous_rescale W.h W.u (fun p hp s => by
      have hpA : p ∈ A := W.preimage_zero ▸ hp
      rw [W.h_fix p hpA, W.h_fix p hpA]) (g := Prod.fst) (n := fun q : X × I => (q.2 : ℝ))
      continuous_fst (by fun_prop)⟩
  preimage_zero := W.preimage_zero
  h_zero := fun x => by simp [projI_zero, W.h_zero]
  h_fix := fun a ha t => W.h_fix a ha _
  h_mem := fun x t h1 ht => by
    change W.h (x, projI ((t : ℝ) / W.u x)) ∈ A
    rcases eq_or_lt_of_le (W.u x).2.1 with h0 | h0
    · have hx : x ∈ A := W.preimage_zero ▸ (show W.u x = 0 from Subtype.ext h0.symm)
      rw [W.h_fix _ hx]; exact hx
    · rw [StableAdams.ArithmeticFractureSquare.Telescope.projI_of_one_le ((one_le_div h0).2 ht)]
      exact W.h_one x h1

end Generic

/-! ### Passage to the `k`-ification -/

section KSpace

open StableAdams.SectionedFibrationClassification

/-- For a compactly generated `Z`, the product `Z × I` is compactly generated. -/
theorem uCompactlyGeneratedSpace_prod_I (Z : Type u) [TopologicalSpace Z]
    [UCompactlyGeneratedSpace.{u} Z] : UCompactlyGeneratedSpace.{u} (Z × I) := by
  have : T2Space (ULift.{u} I) := (Homeomorph.ulift.{u, 0} (X := I)).isEmbedding.t2Space
  have : CompactSpace (ULift.{u} I) := (Homeomorph.ulift.{u, 0} (X := I)).symm.compactSpace
  have := compactlyGeneratedSpace_prod (X := Z) (T := ULift.{u} I)
  let e : Z × ULift.{u} I ≃ₜ Z × I := (Homeomorph.refl Z).prodCongr Homeomorph.ulift
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

/-- NDR data for `A ⊆ P` are NDR data for `A ⊆ kP`. -/
def NDRPair.toKSpace {P : Type u} [TopologicalSpace P] {A : Set P} (D : NDRPair A) :
    NDRPair (show Set (KSpace P) from A) :=
  haveI := uCompactlyGeneratedSpace_prod_I (KSpace P)
  have hc : Continuous (fun x : KSpace P => (show P from x)) :=
    StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit P
  { u := ⟨fun x => D.u (show P from x), D.u.continuous.comp hc⟩
    h := ⟨fun q : KSpace P × I => (show KSpace P from D.h ((show P from q.1), q.2)),
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace P × I) P _).1
        (D.h.continuous.comp ((hc.comp continuous_fst).prodMk continuous_snd))⟩
    preimage_zero := D.preimage_zero
    h_zero := D.h_zero
    h_fix := D.h_fix
    h_mem := D.h_mem }

end KSpace

end StableAdams.ArithmeticFractureSquare.Bar
