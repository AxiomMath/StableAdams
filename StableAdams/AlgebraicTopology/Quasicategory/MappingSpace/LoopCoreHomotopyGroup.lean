module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.PointConcentratedLifting
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.LoopEdge
public import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.LoopClass
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher homotopy of loop mapping objects of a core

For a full subquasicategory `S ⊆ X` and a vertex `x` of its core, the loop mapping object of
`core S` at `x` and that of `X` at `x` have the same higher homotopy groups at the identity loop:
a simplex of `M^L_X(x, x)` all of whose vertices are the identity loop has only degenerate edges,
so it lies in the core (`lmap_core_lift`), and `StableAdams.PLocalStableAdamsConjecture.PiLift.mapπ_bijective` applies.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoreLMap

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx
  StableAdams.PicardFundamentalGroup StableAdams.PLocalStableAdamsConjecture.PiLift

variable {X : SSet.{u}} {S : X.Subcomplex} (hS : CTest.IsFull S)
  [(S : SSet.{u}).Quasicategory] (x : (core (S : SSet.{u}) : SSet.{u}) _⦋0⦌)

/-- The comparison of loop mapping objects along `core S ⟶ X`. -/
abbrev cmp : Core.LMap x x ⟶ Core.LMap ((coreIncl (S := S)).app _ x) ((coreIncl (S := S)).app _ x) :=
  NLMap.lmapMap (coreIncl (S := S)) x x

instance cmp_mono : Mono (cmp x) := by
  have : ∀ U, Mono ((cmp x).app U) := fun U => by
    rw [mono_iff_injective]
    intro σ τ h
    exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h)))
  exact NatTrans.mono_of_mono_app _

/-- The degenerate edge at a vertex. -/
abbrev degE (v : X _⦋0⦌) : X _⦋1⦌ := X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

lemma map_const_one {Y : SSet.{u}} {m : ℕ} (σ : Y _⦋m⦌) (v : Y _⦋0⦌)
    (h : Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op σ = v) (α : ⦋1⦌ ⟶ ⦋m⦌)
    (hα : α = SimplexCategory.const ⦋1⦌ ⦋m⦌ 0) :
    Y.map α.op σ = Y.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v := by
  subst hα
  rw [← h, ← Functor.map_comp_apply, ← op_comp]
  rfl

/-- **Every edge of a loop simplex whose vertices are identity loops is degenerate.** -/
lemma edge_degenerate {m : ℕ} (s : (Core.LMap ((coreIncl (S := S)).app _ x)
      ((coreIncl (S := S)).app _ x)) _⦋m⦌)
    (hv : ∀ k : Fin (m + 1), X.map (ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op s.1 =
      degE ((coreIncl (S := S)).app _ x))
    (α : ⦋1⦌ ⟶ ⦋m + 1⦌) : X.map α.op s.1 = degE ((coreIncl (S := S)).app _ x) := by
  by_cases h0 : α.toOrderHom 0 = 0
  · by_cases h1 : α.toOrderHom 1 = 0
    · apply map_const_one s.1 _ s.2.1
      ext t : 3
      fin_cases t
      · exact h0
      · exact h1
    · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h1
      have : α = ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) := by
        ext t : 3
        fin_cases t
        · exact h0
        · exact hk.symm
      rw [this]
      exact hv k
  · have hne : ∀ t, α.toOrderHom t ≠ 0 := by
      intro t ht
      apply h0
      have := α.toOrderHom.monotone (Fin.zero_le t)
      rw [ht] at this
      exact Fin.le_zero_iff.1 this
    obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' α 0 hne
    rw [op_comp, Functor.map_comp_apply]
    change X.map θ.op (X.map (SimplexCategory.δ (0 : Fin (m + 2))).op s.1) = _
    rw [s.2.2, ← Functor.map_comp_apply, ← op_comp]
    rfl

variable [X.Quasicategory] in
include hS in
/-- **Lifting**: a map `Δ[m] ⟶ M^L_X(x, x)` all of whose vertices are a given identity loop factors
through the core. -/
theorem lmap_core_lift (a : (Core.LMap x x) _⦋0⦌)
    (ha : ((cmp x).app _ a).1 = degE ((coreIncl (S := S)).app _ x)) (m : ℕ)
    (g : (Δ[m] : SSet.{u}) ⟶ Core.LMap ((coreIncl (S := S)).app _ x) ((coreIncl (S := S)).app _ x))
    (hg : AllAt g ((cmp x).app _ a)) : ∃ g', g' ≫ cmp x = g := by
  let s := SSet.yonedaEquiv g
  have hv : ∀ k : Fin (m + 1), X.map (ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op s.1 =
      degE ((coreIncl (S := S)).app _ x) := by
    intro k
    have h := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ Core.LMap ((coreIncl (S := S)).app _ x)
        ((coreIncl (S := S)).app _ x) => (SSet.yonedaEquiv z).1)
      (hg (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ k))))
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [NLMap.app_eq_map, Equiv.apply_symm_apply, Core.yoneda_const] at h
    refine h.trans ?_
    change X.map _ ((cmp x).app _ a).1 = _
    rw [ha, ← Functor.map_comp_apply, ← op_comp]
    rfl
  have hall := edge_degenerate x s hv
  let sS : (S : SSet.{u}) _⦋m + 1⦌ :=
    ⟨s.1, StableAdams.PicardGammaSpace.FullCore.lmap_simplex_mem hS x.1 x.1 s⟩
  have hcore : sS ∈ (core (S : SSet.{u})).obj (op ⦋m + 1⦌) := by
    rw [StableAdams.PicardGammaSpace.FullCore.core_eq_preimage hS]
    intro α
    change IsEquivEdge (SSet.Edge.mk' (X.map α.op s.1))
    rw [hall α, degE, const_one_zero_eq_σ]
    exact isEquivEdge_degen _
  let t : (Core.LMap x x) _⦋m⦌ :=
    ⟨⟨sS, hcore⟩, Subtype.ext (Subtype.ext s.2.1), Subtype.ext (Subtype.ext s.2.2)⟩
  refine ⟨SSet.yonedaEquiv.symm t, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

variable [X.Quasicategory] in
include hS in
/-- **The core loop mapping object has the higher homotopy of the ambient one.** -/
theorem cmp_mapπ_bijective [KanComplex (Core.LMap x x)] (a : (Core.LMap x x) _⦋0⦌)
    (ha : ((cmp x).app _ a).1 = degE ((coreIncl (S := S)).app _ x)) (n : ℕ) :
    haveI := Core.LMap_kanComplex ((coreIncl (S := S)).app _ x) ((coreIncl (S := S)).app _ x)
    Function.Bijective (mapπ (cmp x) rfl : π (Core.LMap x x) (n + 1) a → π _ (n + 1) ((cmp x).app _ a)) :=
  haveI := Core.LMap_kanComplex ((coreIncl (S := S)).app _ x) ((coreIncl (S := S)).app _ x)
  mapπ_bijective (cmp x) a (lmap_core_lift hS x a ha) n

/-- The identity loop maps to the degenerate edge. -/
lemma cmp_idLoop :
    ((cmp x).app _ (ofPt x (RelativeMorphism.const : (core (S : SSet.{u}) : SSet.{u}).PtSimplex 1 x))).1 =
      degE ((coreIncl (S := S)).app _ x) := by
  change (coreIncl (S := S)).app _ (SSet.yonedaEquiv (SSet.const x)) = _
  rw [Core.yoneda_const, NatTrans.naturality_apply]

/-! ### The Picard core -/

section Picard

variable {E : SSet.{u}} (P : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation P)
  [(StableAdams.PicardGammaSpace.InvertibleFiberCore.presentationFibre P).Quasicategory]

/-- **At the identity loop of any vertex of the invertible original core `K`, the loop mapping
object of `K` and that of the original fibre have the same higher homotopy groups.** -/
theorem picard_cmp_bijective (y : (K P hm) _⦋0⦌) (n : ℕ) :
    haveI : KanComplex (Core.LMap (X := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm :
      SSet.{u}) : SSet.{u})) y y) := Core.LMap_kanComplex y y
    haveI := Core.LMap_kanComplex
      ((coreIncl (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm)).app _ y)
      ((coreIncl (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm)).app _ y)
    Function.Bijective (mapπ (cmp (S := StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm) y) rfl :
      π _ (n + 1) (ofPt (K := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm :
        SSet.{u}) : SSet.{u})) y RelativeMorphism.const) → π _ (n + 1) _) :=
  haveI : KanComplex (Core.LMap (X := (core (StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleFull P hm :
    SSet.{u}) : SSet.{u})) y y) := Core.LMap_kanComplex y y
  cmp_mapπ_bijective (StableAdams.PicardGammaSpace.FullCore.isFull_full _) y _ (cmp_idLoop y) n

end Picard

end StableAdams.PLocalStableAdamsConjecture.CoreLMap
