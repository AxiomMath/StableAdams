module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.WellPointed
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.AdjunctionModels
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations of simplicial subsets and their intersections

For a simplicial set `K` and
simplicial subsets `A B : K.Subcomplex`:

* `|A| → |K|` is a closed embedding (`isClosedEmbedding_toTop_ι`), and a point of `|K|` lies in
  `|A|` iff the label of its open cell lies in `A` (`mem_range_toTop_ι_iff`);
* `range |A ⊓ B| = range |A| ∩ range |B|` (`range_toTop_ι_inf`), and the CW subcomplexes match
  (`coe_realSubcomplex_inf`, `realSubcomplex_inf_I`);
* a CW structure transports along a homeomorphism (`transportCW`); this gives CW structures and
  Hausdorffness on any realization functor isomorphic to `SSet.toTop` (`cwOfIso`,
  `t2Space_ofIso`), in particular on the legacy realization (`legacyCW`, `legacyT2`).

The baseline realization is Mathlib's `SSet.toTop` with the CW structure
`StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex`.
-/

open CategoryTheory Opposite Simplicial Set Topology

universe u

namespace StableAdams.ArithmeticFractureSquare.RealizationIntersections

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RealizationCW StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison
  StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.CompactFactor

/-! ### The realization of a simplicial subset is closed -/

/-- `|A| → |K|` is a closed embedding. -/
theorem isClosedEmbedding_toTop_ι {K : SSet.{u}} (A : K.Subcomplex) :
    IsClosedEmbedding (SSet.toTop.map A.ι) :=
  ClosedMono.isClosedEmbedding_toTop_map A.ι

/-! ### Points of a realized subcomplex -/

/-- A point of `|K|` lies in `|A|` iff the label of its (unique) open cell lies in `A`. -/
theorem mem_range_toTop_ι_iff {K : SSet.{u}} (A : K.Subcomplex) (z : SSet.toTop.obj K) :
    z ∈ range (SSet.toTop.map A.ι) ↔
      ∀ (k : ℕ) (y : K.nonDegenerate k) (w : stdSimplex ℝ (Fin (k + 1))),
        (∀ i, 0 < w i) → simplex y.1 w = z → y.1 ∈ A.obj (op ⦋k⦌) := by
  constructor
  · intro hz k y w hw hyw
    rw [← iUnion_openCell_eq A] at hz
    simp only [mem_iUnion] at hz
    obtain ⟨n, ⟨y', hy'⟩, hz⟩ := hz
    change K.nonDegenerate n at y'
    change y'.1 ∈ A.obj (op ⦋n⦌) at hy'
    rw [openCell_eq] at hz
    obtain ⟨w', hw', hz⟩ := hz
    obtain ⟨rfl, hyy, -⟩ := canon_unique y y' w w' hw hw' (hyw.trans hz.symm)
    cases eq_of_heq hyy
    exact hy'
  · intro h
    obtain ⟨k, y, w, hw, rfl⟩ := exists_canon_point z
    let a : (A : SSet.{u}) _⦋k⦌ := ⟨y.1, h k y w hw rfl⟩
    exact ⟨simplex a w, (simplex_ι_app A a w).symm⟩

/-! ### Intersections -/

/-- **The realization of an intersection is the intersection of the realizations.** -/
theorem range_toTop_ι_inf {K : SSet.{u}} (A B : K.Subcomplex) :
    range (SSet.toTop.map (A ⊓ B).ι) =
      range (SSet.toTop.map A.ι) ∩ range (SSet.toTop.map B.ι) := by
  ext z
  simp only [mem_inter_iff, mem_range_toTop_ι_iff]
  constructor
  · intro h
    exact ⟨fun k y w hw hz => (h k y w hw hz).1, fun k y w hw hz => (h k y w hw hz).2⟩
  · rintro ⟨hA, hB⟩ k y w hw hz
    exact ⟨hA k y w hw hz, hB k y w hw hz⟩

/-- The CW subcomplex of `A ⊓ B` has carrier the intersection of the carriers. -/
theorem coe_realSubcomplex_inf {K : SSet.{u}} (A B : K.Subcomplex) :
    (realSubcomplex (A ⊓ B) : Set (SSet.toTop.obj K)) =
      (realSubcomplex A : Set (SSet.toTop.obj K)) ∩ realSubcomplex B :=
  range_toTop_ι_inf A B

/-- The cells of the CW subcomplex of `A ⊓ B` are the cells common to both. -/
theorem realSubcomplex_inf_I {K : SSet.{u}} (A B : K.Subcomplex) (n : ℕ) :
    (realSubcomplex (A ⊓ B)).I n = (realSubcomplex A).I n ∩ (realSubcomplex B).I n := rfl

/-! ### Transporting a CW structure along a homeomorphism -/

section TransportCW

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- A CW structure on `X` (with carrier `univ`) transported along a homeomorphism `h : Y ≃ₜ X`:
the same cells, with characteristic maps `h.symm ∘ map`. -/
@[instance_reducible]
noncomputable def transportCW [Topology.CWComplex (Set.univ : Set X)] (h : Y ≃ₜ X) :
    Topology.CWComplex (Set.univ : Set Y) where
  cell n := Topology.RelCWComplex.cell (Set.univ : Set X) n
  map n i := (Topology.RelCWComplex.map (C := (Set.univ : Set X)) n i).transEquiv h.symm.toEquiv
  source_eq n i := Topology.RelCWComplex.source_eq (C := (Set.univ : Set X)) n i
  continuousOn n i := h.symm.continuous.comp_continuousOn
    (Topology.RelCWComplex.continuousOn (C := (Set.univ : Set X)) n i)
  continuousOn_symm n i := by
    refine (Topology.RelCWComplex.continuousOn_symm (C := (Set.univ : Set X)) n i).comp
      h.continuous.continuousOn ?_
    intro y hy
    simpa using hy
  pairwiseDisjoint' := by
    intro a _ b _ hab
    have := Topology.RelCWComplex.pairwiseDisjoint (C := (Set.univ : Set X)) (mem_univ a)
      (mem_univ b) hab
    simp only [Function.onFun, PartialEquiv.coe_transEquiv, image_comp] at this ⊢
    exact (disjoint_image_iff h.symm.injective).2 this
  mapsTo' n i := by
    obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := (Set.univ : Set X)) n i
    refine ⟨I, fun x hx => ?_⟩
    have := hI hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨m, hm, j, hj, p, hp, he⟩ := this
    refine ⟨m, hm, j, hj, p, hp, ?_⟩
    simp only [PartialEquiv.coe_transEquiv, Function.comp_apply]
    rw [he]
  closed' A _ hA := by
    have hA' : IsClosed (h.symm ⁻¹' A) := by
      refine Topology.RelCWComplex.closed' (C := (Set.univ : Set X)) _ (subset_univ _)
        ⟨fun n j => ?_, by simp⟩
      have := (hA n j).preimage h.symm.continuous
      convert this using 1
      simp only [PartialEquiv.coe_transEquiv, image_comp, preimage_inter]
      rw [show ⇑h.symm.toEquiv = ⇑h.symm from rfl, h.symm.preimage_image]
    simpa using hA'.preimage h.symm.symm.continuous
  union' := by
    have := Topology.RelCWComplex.union' (C := (Set.univ : Set X))
    rw [empty_union] at this
    simp only [PartialEquiv.coe_transEquiv, image_comp]
    rw [← image_iUnion₂, this, image_univ, h.symm.toEquiv.range_eq_univ]

end TransportCW

/-! ### Transport to realization models isomorphic to the baseline -/

section Transport

variable {F : SSet.{u} ⥤ TopCat.{u}} (e : F ≅ SSet.toTop.{u})
include e

/-- The component homeomorphism `F K ≃ₜ |K|` of a natural isomorphism `e : F ≅ SSet.toTop`. -/
noncomputable abbrev compHomeo (K : SSet.{u}) : F.obj K ≃ₜ SSet.toTop.obj K :=
  TopCat.homeoOfIso (e.app K)

/-- The transported CW structure on `F K`: cells the nondegenerate simplices of `K`, characteristic
maps those of `|K|` composed with `(e_K)⁻¹`. -/
noncomputable abbrev cwOfIso (K : SSet.{u}) : Topology.CWComplex (Set.univ : Set (F.obj K)) :=
  transportCW (compHomeo e K)

lemma t2Space_ofIso (K : SSet.{u}) : T2Space (F.obj K) :=
  (compHomeo e K).isEmbedding.t2Space

end Transport

/-! ### The legacy realization -/

section Models

open StableAdams.GammaSpaceHomotopyTheory.Models

/-- The CW structure on the legacy realization `L_o K`, transported along `θ_K`. -/
noncomputable scoped instance legacyCW (K : SSet.{u}) :
    Topology.CWComplex (Set.univ : Set (CoordinateSimplex.realization.obj K)) :=
  cwOfIso theta K

scoped instance legacyT2 (K : SSet.{u}) : T2Space (CoordinateSimplex.realization.obj K) :=
  t2Space_ofIso theta K

end Models

end StableAdams.ArithmeticFractureSquare.RealizationIntersections
