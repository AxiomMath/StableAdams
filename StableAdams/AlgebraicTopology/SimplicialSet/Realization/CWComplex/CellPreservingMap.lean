module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.CellularMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.IteratedSuspension
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.SuspensionSubcomplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cell-preserving maps and the realized suspended monomorphism

Ingredient of `suspended-one-mono-relative-excision` (cellularity of the gluing map
`A_k ≅ E ⊆ B_k → C_k` for the CW structure of the subcomplex `E`).

A map `g` of CW complexes is *cell-preserving* (`CellMap g`) if it maps every open `m`-cell onto
an open `m`-cell. Such a map reflects skeleta (`CellMap.reflect`): `g y ∈ X'^{(<n)}` implies
`y ∈ X^{(<n)}`. The realization of a simplicial monomorphism is cell-preserving
(`cellMap_realMono`: the interior of a nondegenerate simplex goes onto the interior of its
nondegenerate image), and the ordered reduced suspension of an injective based cell-preserving
map is cell-preserving (`CellMap.susp`), hence so are all `Σᵏ |i|` (`cellMap_iterSusp_realMono`).
-/

open CategoryTheory Set Topology Topology.RelCWComplex
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.ArithmeticFractureSquare.CWCylinder

/-- `g` maps every open `m`-cell onto an open `m`-cell. -/
def CellMap {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [T2Space X']
    [CWComplex (univ : Set X)] [CWComplex (univ : Set X')] (g : X → X') : Prop :=
  ∀ (m : ℕ) (c : cell (univ : Set X) m), ∃ c' : cell (univ : Set X') m,
    g '' openCell m c = openCell m c'

section Reflect

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] [T2Space X] [T2Space X']
  [CWComplex (univ : Set X)] [CWComplex (univ : Set X')]

omit [T2Space X] [T2Space X'] in
theorem exists_mem_openCell (y : X) : ∃ (m : ℕ) (c : cell (univ : Set X) m), y ∈ openCell m c := by
  have : y ∈ ⋃ (m : ℕ) (c : cell (univ : Set X) m), openCell m c := by
    rw [CWComplex.iUnion_openCell_eq_complex]; exact mem_univ y
  simpa only [mem_iUnion] using this

/-- **Cell-preserving maps reflect skeleta.** -/
theorem CellMap.reflect {g : X → X'} (hg : CellMap g) {n : ℕ∞} {y : X}
    (hy : g y ∈ (skeletonLT (univ : Set X') n : Set X')) :
    y ∈ (skeletonLT (univ : Set X) n : Set X) := by
  obtain ⟨m, c, hc⟩ := exists_mem_openCell y
  obtain ⟨c', hc'⟩ := hg m c
  have hgy : g y ∈ openCell m c' := hc' ▸ mem_image_of_mem g hc
  have hmn : (m : ℕ∞) < n := by
    by_contra h
    push Not at h
    exact (disjoint_skeletonLT_openCell (C := (univ : Set X')) h).le_bot ⟨hy, hgy⟩
  exact CWComplex.mem_skeletonLT_iff.2 ⟨m, hmn, c, hc⟩

end Reflect

/-! ### Realized monomorphisms -/

section Real

open RealizationPiZero RealizationCW StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison StableAdams.GammaSpaceHomotopyTheory.TwoSidedNerveBarComparison.Cellular

/-- `|f|` maps the open cell of `x` onto the open cell of `f x`. -/
theorem toTop_map_openCell {K L : SSet.{u}} (f : K ⟶ L) [Mono f] {n : ℕ}
    (x : K.nonDegenerate n) :
    SSet.toTop.map f '' openCell (C := (univ : Set (SSet.toTop.obj K))) n x =
      openCell (C := (univ : Set (SSet.toTop.obj L))) n (mapNonDeg f x) := by
  rw [openCell_eq, openCell_eq, ← image_comp]
  congr 1
  funext t
  exact simplex_naturality f x.1 t

/-- **The realization of a simplicial monomorphism is cell-preserving.** -/
theorem cellMap_toTop_mono {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    CellMap (SSet.toTop.map f) :=
  fun _ x => ⟨mapNonDeg f x, toTop_map_openCell f x⟩

theorem cellMap_realMono {K L : PtSSet.{u}} (f : K ⟶ L) [Mono (PtSSet.toSSet.map f)] :
    CellMap (ReducedSuspensionCWStructure.Susp.realHom f).f :=
  cellMap_toTop_mono (PtSSet.toSSet.map f)

end Real

/-! ### Suspension -/

section Susp

variable {P P' : PtCW.{u}}

theorem openCell_susp_zero (P : PtCW.{u}) (c : cell (univ : Set P.susp.X) 0) :
    openCell (C := (univ : Set P.susp.X)) 0 c = {P.susp.x₀} := by
  rw [susp_c₀_eq P c, openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]
  exact P.susp.hc₀

/-- **The suspension of an injective based cell-preserving map is cell-preserving.** -/
theorem CellMap.susp (g : P.Hom P') (hinj : Function.Injective g.f) (hg : CellMap g.f) :
    CellMap g.susp.f := by
  intro m c
  rcases m with _ | a
  · refine ⟨P'.susp.c₀, ?_⟩
    rw [openCell_susp_zero, openCell_susp_zero, image_singleton]
    exact congrArg _ g.susp.map_pt
  · obtain ⟨j, rfl⟩ := (susp_cellSuccEquiv P a).symm.surjective c
    obtain ⟨c', hc'⟩ := hg a j.1
    have hne : (⟨a, c'⟩ : Σ m, cell (univ : Set P'.X) m) ≠ ⟨0, P'.c₀⟩ := by
      intro h
      obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl := eq_of_heq h'
      apply j.2
      have h0 : openCell (C := (univ : Set P'.X)) 0 P'.c₀ = {P'.x₀} := by
        rw [openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton]; exact P'.hc₀
      obtain ⟨y, hy⟩ := openCell_nonempty (C := (univ : Set P.X)) 0 j.1
      have hgy : g.f y ∈ ({P'.x₀} : Set P'.X) := h0 ▸ hc' ▸ mem_image_of_mem g.f hy
      have hy0 : y = P.x₀ := hinj (hgy.trans g.map_pt.symm)
      have hj : openCell (C := (univ : Set P.X)) 0 j.1 = openCell 0 P.c₀ := by
        have e1 : openCell (C := (univ : Set P.X)) 0 j.1 = {y} := by
          have hy' := hy
          rw [openCell_zero_eq_singleton] at hy' ⊢
          rw [mem_singleton_iff.1 hy']
        rw [e1, hy0, openCell_zero_eq_singleton, ← closedCell_zero_eq_singleton, P.hc₀]
      rw [openCell_zero_injective (C := (univ : Set P.X)) hj]
    refine ⟨(susp_cellSuccEquiv P' a).symm ⟨c', hne⟩, ?_⟩
    have e1 := openCell_susp_succ P.x₀ P.c₀ P.hc₀ j
    have e2 := openCell_susp_succ P'.x₀ P'.c₀ P'.hc₀ ⟨c', hne⟩
    erw [e1, e2]
    rw [← hc']
    ext q
    constructor
    · rintro ⟨_, ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩, rfl⟩
      exact ⟨(t, g.f x), ⟨ht, x, hx, rfl⟩, rfl⟩
    · rintro ⟨⟨t, _⟩, ⟨ht, x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨(t, x), ⟨ht, hx⟩, rfl⟩, rfl⟩

/-- The iterated suspension of an injective based cell-preserving map. -/
theorem CellMap.iterSusp (g : P.Hom P') (hinj : Function.Injective g.f) (hg : CellMap g.f) :
    ∀ k, Function.Injective (g.iterSusp k).f ∧ CellMap (g.iterSusp k).f
  | 0 => ⟨hinj, hg⟩
  | k + 1 => by
    obtain ⟨h1, h2⟩ := CellMap.iterSusp g hinj hg k
    exact ⟨Susp.map_injective (g.iterSusp k).f (g.iterSusp k).map_pt h1, CellMap.susp (g.iterSusp k) h1 h2⟩

/-- **Every `Σᵏ |i|` of a simplicial monomorphism is cell-preserving**, hence reflects skeleta. -/
theorem cellMap_iterSusp_realMono {K L : PtSSet.{u}} (f : K ⟶ L) [Mono (PtSSet.toSSet.map f)]
    (k : ℕ) : CellMap ((ReducedSuspensionCWStructure.Susp.realHom f).iterSusp k).f :=
  (CellMap.iterSusp (ReducedSuspensionCWStructure.Susp.realHom f) (iterSusp_realMono f 0).injective (cellMap_realMono f) k).2

end Susp

end StableAdams.GammaSpaceHomotopyTheory.SuspendedRelativeExcision
