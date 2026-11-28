module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.Skeleton
public import StableAdams.AlgebraicTopology.BarConstruction.Proper.LatchingCofibration
public import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Collars of the suspension smash skeleta

Collars of the cube
boundary give the usual relative cell inclusions; their homotopies descend because they fix the
boundary, and continuity of their time parameter follows from the quotient test with the compact
interval.

For a locally compact Hausdorff group `G` and every `n`, `d`:

* `skelCellNDR`: explicit NDR data for the boundary `∐_{|J| = d + 1} G^J × ∂I^J` of the cells,
  built from the radial collar of `∂I ⊂ I` (`intervalBoundaryNDR`), the finite union of
  coordinate subspaces (`ndrCoordUnitUnion`), the trivial pair on `G^J`, and the sum over `J`;
* `skelCollarNDR`: NDR data for `X_n^{(d)} ⊂ X_n^{(d + 1)}`, descended to the attachment pushout
  (`descNDR`; the deformation fixes the boundary, so it descends, and its continuity is the
  pushout test with the interval `Pushout.continuous_prod_of`) and transported along
  `skelAttachHomeo`;
* `isClosedHEP_skel_succ`: the skeleton inclusion is a closed HEP inclusion;
* `isClosedHEP_skel`: every skeleton is a closed HEP subspace of the whole smash;
* `isClosedHEP_base`: the basepoint is a closed HEP subspace (the smash is well pointed).

All HEP statements hold for targets in every universe.
-/

open Topology Set unitInterval StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.NDR

noncomputable section

universe u v w

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

open StableAdams.ArithmeticFractureSquare.Telescope (HasHEP)

/-! ### Generic NDR constructions -/

section Generic

/-- **NDR data on a sum.** Fibrewise NDR data `(Aᵢ ⊂ Xᵢ)` give NDR data for
`{x | x.2 ∈ A_{x.1}} ⊂ Σ i, Xᵢ`. -/
def ndrSigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {A : ∀ i, Set (X i)}
    (D : ∀ i, NDRPair (A i)) : NDRPair {x : Σ i, X i | x.2 ∈ A x.1} where
  u := ⟨fun x => (D x.1).u x.2, continuous_sigma fun i => (D i).u.continuous⟩
  h := ⟨fun q => ⟨q.1.1, (D q.1.1).h (q.1.2, q.2)⟩, by
    have : (fun q : (Σ i, X i) × I => (⟨q.1.1, (D q.1.1).h (q.1.2, q.2)⟩ : Σ i, X i)) =
        (fun z : Σ i, X i × I => (⟨z.1, (D z.1).h z.2⟩ : Σ i, X i)) ∘
          (Homeomorph.sigmaProdDistrib (X := X) (Y := I)) := by
      funext ⟨⟨i, x⟩, t⟩; rfl
    rw [this]
    exact (continuous_sigma fun i => Continuous.comp (g := (Sigma.mk i : X i → Σ i, X i)) continuous_sigmaMk (D i).h.continuous).comp
      (Homeomorph.sigmaProdDistrib (X := X) (Y := I)).continuous⟩
  preimage_zero := by
    ext ⟨i, x⟩
    simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, mem_ofPred_eq]
    exact (D i).u_eq_zero_iff x
  h_zero := fun ⟨i, x⟩ => by
    simp only [ContinuousMap.coe_mk, (D i).h_zero]
  h_fix := fun ⟨i, x⟩ hx t => by
    simp only [ContinuousMap.coe_mk, (D i).h_fix _ hx]
  h_mem := fun ⟨i, x⟩ t h1 ht => (D i).h_mem x t h1 ht

/-- **NDR data of a clopen subspace**: the indicator of the complement and the constant
deformation. -/
def ndrOfIsClopen {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsClopen A) : NDRPair A := by
  classical
  exact
  { u := ⟨fun x => if x ∈ A then 0 else 1,
      continuous_if (by simp [hA.frontier_eq]) continuousOn_const continuousOn_const⟩
    h := ContinuousMap.fst
    preimage_zero := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx]
    h_zero := fun _ => rfl
    h_fix := fun _ _ _ => rfl
    h_mem := fun x t h1 _ => by
      by_contra hx
      change x ∉ A at hx
      simp [hx] at h1 }

end Generic

variable (G : Type u) [TopologicalSpace G] [Group G] [LocallyCompactSpace G] [T2Space G] (n : ℕ)

/-! ### The collar of the cell boundary -/

/-- The boundary `∂I^J = {s | ∃ j, s j ∈ ∂I}` of a cube. -/
lemma skelCellBoundary_eq (k : ℕ) :
    skelCellBoundary G n k = {x : SkelCells G n k | x.2 ∈ (univ : Set (x.1.1 → G)) ×ˢ
      (Bar.coordUnitUnion CWHEP.intervalBoundary : Set (x.1.1 → I))} := by
  ext x
  simp only [skelCellBoundary, mem_ofPred_eq, mem_prod, mem_univ, true_and, Bar.coordUnitUnion,
    CWHEP.intervalBoundary, mem_insert_iff, mem_singleton_iff]

/-- NDR data for `G^J × ∂I^J ⊂ G^J × I^J`, `J` nonempty: the trivial pair on `G^J` times the
union of the coordinate collars of `∂I ⊂ I`. -/
def cubeCellNDR (J : Finset (Fin n)) (hJ : J.Nonempty) :
    NDRPair ((univ : Set (J → G)) ×ˢ (Bar.coordUnitUnion CWHEP.intervalBoundary : Set (J → I))) :=
  haveI : Nonempty J := hJ.to_subtype
  ndrProd (ndrUniv (J → G)) (Bar.ndrCoordUnitUnion CWHEP.intervalBoundaryNDR)

/-- **The collar of the cell boundary.** NDR data for `∐_{|J| = d + 1} G^J × ∂I^J` in
`∐_{|J| = d + 1} G^J × I^J`. -/
def skelCellNDR (d : ℕ) : NDRPair (skelCellBoundary G n (d + 1)) :=
  Bar.NDRPair.ofEq (ndrSigma fun J : {J : Finset (Fin n) // J.card = d + 1} =>
    cubeCellNDR G n J.1 (Finset.card_pos.1 (by rw [J.2]; exact Nat.succ_pos d)))
    (skelCellBoundary_eq G n (d + 1)).symm

/-! ### The relative cell inclusion `X_n^{(d)} ⊂ X_n^{(d + 1)}` -/

/-- The image of the `d`-skeleton under the attachment homeomorphism. -/
lemma preimage_skelAttachHomeo_symm (d : ℕ) :
    (skelAttachHomeo G n d).symm ⁻¹' range (Pushout.inX (skelAttach G n d)) =
      (Subtype.val ⁻¹' skel G n d : Set (skel G n (d + 1))) := by
  ext x
  simp only [mem_preimage, mem_range]
  constructor
  · rintro ⟨y, hy⟩
    have : skelAttachHomeo G n d (Pushout.inX _ y) = x := by
      rw [hy]; exact (skelAttachHomeo G n d).apply_symm_apply x
    rw [← this, skelAttachHomeo_inX]
    exact y.2
  · intro hx
    refine ⟨⟨x.1, hx⟩, ?_⟩
    apply (skelAttachHomeo G n d).injective
    rw [(skelAttachHomeo G n d).apply_symm_apply]
    exact Subtype.ext (skelAttachHomeo_inX G n d _)

/-- **The collar NDR data of the skeleton inclusion.** The cell collars descend to the attachment
pushout (they fix the boundary) and are transported along `skelAttachHomeo`. -/
def skelCollarNDR (d : ℕ) : NDRPair (Subtype.val ⁻¹' skel G n d : Set (skel G n (d + 1))) :=
  Bar.NDRPair.ofEq
    (Bar.NDRPair.transfer (Pushout.descNDR (skelAttach G n d) (skelCellNDR G n d)) (skelAttachHomeo G n d))
    (preimage_skelAttachHomeo_symm G n d)

/-- **`X_n^{(d)} ⊂ X_n^{(d + 1)}` is a closed HEP inclusion.** -/
theorem isClosedHEP_skel_succ (d : ℕ) :
    IsClosedHEP.{w} (Subtype.val ⁻¹' skel G n d : Set (skel G n (d + 1))) :=
  (skelCollarNDR G n d).isClosedHEP

/-! ### Skeleta in the whole smash -/

/-- **Every skeleton is a closed HEP subspace of the smash.** -/
theorem isClosedHEP_skel (d : ℕ) : IsClosedHEP.{w} (skel G n d) := by
  suffices h : ∀ m d, n ≤ d + m → IsClosedHEP.{u} (skel G n d) from
    (ndr_of_closed_hep (h n d (Nat.le_add_left n d))).some.isClosedHEP
  intro m
  induction m with
  | zero =>
    intro d hd
    rw [skel_eq_univ G n (by omega)]
    exact (ndrUniv _).isClosedHEP
  | succ m ih =>
    intro d hd
    exact isClosedHEP_trans (skel_mono G n (Nat.le_succ d)) (ih (d + 1) (by omega))
      (isClosedHEP_skel_succ G n d)

/-! ### The basepoint -/

/-- The fixed vertex `v₊^{∧ n}`, the characteristic map of the empty subset. -/
def plusVertex : Smash (Susp G) (vMinus G) n :=
  charMap G n ∅ (fun j => absurd j.2 (Finset.notMem_empty _),
    fun j => absurd j.2 (Finset.notMem_empty _))

/-- The `0`-skeleton is the basepoint and the fixed vertex. -/
lemma mem_skel_zero {x : Smash (Susp G) (vMinus G) n} (hx : x ∈ skel G n 0) :
    x = Smash.base _ _ n ∨ x = plusVertex G n := by
  rcases hx with hx | ⟨J, hJ, y, rfl⟩
  · exact Or.inl hx
  · right
    obtain rfl : J = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hJ)
    unfold plusVertex
    congr 1
    ext j <;> exact absurd j.2 (Finset.notMem_empty _)

/-- The basepoint is clopen in the `0`-skeleton. -/
lemma isClopen_base_skel_zero :
    IsClopen (Subtype.val ⁻¹' {Smash.base _ _ n} : Set (skel G n 0)) := by
  refine ⟨isClosed_singleton.preimage continuous_subtype_val, ?_⟩
  have : (Subtype.val ⁻¹' {Smash.base _ _ n} : Set (skel G n 0))ᶜ =
      Subtype.val ⁻¹' ({plusVertex G n} \ {Smash.base _ _ n}) := by
    ext ⟨x, hx⟩
    simp only [mem_compl_iff, mem_preimage, mem_singleton_iff, mem_sdiff]
    constructor
    · intro hne
      exact ⟨(mem_skel_zero G n hx).resolve_left hne, hne⟩
    · exact fun h => h.2
  rw [← isClosed_compl_iff, this]
  exact (((finite_singleton _).sdiff).isClosed).preimage continuous_subtype_val

/-- **The smash is well pointed**: the basepoint is a closed HEP subspace. -/
theorem isClosedHEP_base : IsClosedHEP.{w} ({Smash.base _ _ n} : Set (Smash (Susp G) (vMinus G) n)) :=
  isClosedHEP_trans (fun _ hx => (mem_singleton_iff.1 hx) ▸ base_mem_skel G n 0)
    (isClosedHEP_skel.{u, u} G n 0) (ndrOfIsClopen (isClopen_base_skel_zero G n)).isClosedHEP

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
