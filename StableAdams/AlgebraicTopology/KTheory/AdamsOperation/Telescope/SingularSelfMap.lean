module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.StageRepresentative
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularInfiniteGrassmannian
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The chain stages of the telescope `T` and their singular simplices

* `mono_toSSet_map`: the singular map of an injective continuous map is a monomorphism
  (`toSSet_map_symm` computes the singular map on a simplex); in particular the singular maps of
  the chain maps are monomorphisms (`mono_eT`);
* the telescope chains: for a virtual rank `d : ℤ`, the stages `G(d⁺ + k, 2k)` at telescope level `d⁻ + k`
  (`aT`, `nT`), the actual inclusions `ιT d k` (`inclStage`), linked by the actual stabilization
  `aG ∘ sG` (prepend a unit, then pad: `eT`), with **`ιT_eT`**, `ιT_injective`, `vrank_ιT` (virtual rank `d`) and
  **`exists_lift_T`**: every singular simplex of `T` factors through a chain stage (`exists_stage_rep`,
  `stgT_shiftT`, `sInf_stg`, `padG_aG`).
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open SSet SSet.modelCategoryQuillen StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Generic gluing -/

section Generic

variable {D : Type} {W : TopCat.{0}} {Z : SSet.{0}}

abbrev Dlt (U : SimplexCategoryᵒᵖ) : Type := stdSimplex ℝ (Fin (U.unop.len + 1))

theorem toSSet_map_symm {X Y : TopCat.{0}} (f : X ⟶ Y) (U : SimplexCategoryᵒᵖ) (τ : C(Dlt U, X)) :
    (TopCat.toSSet.map f).app U ((X.toSSetObjEquivSet U).symm τ) = (Y.toSSetObjEquivSet U).symm (f.hom.comp τ) := by
  apply (Y.toSSetObjEquivSet U).injective
  rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquivSet_toSSet_map, Equiv.apply_symm_apply]

theorem mono_toSSet_map {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f) :
    Mono (TopCat.toSSet.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y h
  apply (TopCat.toSSetObjEquiv _ U).injective
  have h3 := congrArg (TopCat.toSSetObjEquiv Y U) h
  rw [toSSet_map_apply, toSSet_map_apply] at h3
  exact ContinuousMap.ext fun z => hf (congrArg (fun F => F z) h3)

end Generic

/-! ### The telescope chains -/

/-- Telescope level of the `k`-th stage of virtual rank `d`. -/
def aT (d : ℤ) (k : ℕ) : ℕ := (-d).toNat + k
/-- Rank of the `k`-th stage of virtual rank `d`. -/
def nT (d : ℤ) (k : ℕ) : ℕ := d.toNat + k

/-- The `k`-th stage `G(d⁺ + k, 2k)`. -/
abbrev YT (d : ℤ) (k : ℕ) : TopCat.{0} := TopCat.of (Grass (nT d k) (2 * k))

/-- Prepend a unit. -/
def sGc (n N : ℕ) : C(Grass n N, Grass (n + 1) (N + 1)) := ⟨sG, continuous_sG⟩

/-- The chain map `aG ∘ sG`. -/
def eT (d : ℤ) (k : ℕ) : YT d k ⟶ YT d (k + 1) :=
  TopCat.ofHom ((aGc (nT d k + 1) (2 * k + 1)).comp (sGc (nT d k) (2 * k)))

/-- The stage inclusion. -/
def ιT (d : ℤ) (k : ℕ) : YT d k ⟶ TopCat.of Tel := TopCat.ofHom (inclStage (aT d k) (nT d k) (2 * k))

theorem inclStage_sG (a n N : ℕ) : (inclStage (a + 1) (n + 1) (N + 1)).comp (sGc n N) = inclStage a n N :=
  ContinuousMap.ext fun P => by
    change stgT (a + 1) ⟨n + 1, stgG (n + 1) (N + 1) (sG P)⟩ = stgT a ⟨n, stgG n N P⟩
    rw [← sInf_stg]
    exact stgT_shiftT a ⟨n, stgG n N P⟩

theorem ιT_eT (d : ℤ) (k : ℕ) : eT d k ≫ ιT d (k + 1) = ιT d k := by
  apply TopCat.hom_ext
  change (inclStage (aT d k + 1) (nT d k + 1) (2 * k + 2)).comp
    ((aGc (nT d k + 1) (2 * k + 1)).comp (sGc (nT d k) (2 * k))) = inclStage (aT d k) (nT d k) (2 * k)
  rw [← ContinuousMap.comp_assoc, inclStage_aG, inclStage_sG]

theorem inclStage_injective (a n N : ℕ) : Function.Injective (inclStage a n N) := fun P Q h => by
  have h1 := stgT_injective a h
  have h2 : stgG n N P = stgG n N Q := eq_of_heq (Sigma.mk.inj h1).2
  exact padG_injective n N (congrArg Subtype.val h2)

theorem ιT_injective (d : ℤ) (k : ℕ) : Function.Injective (ιT d k) := inclStage_injective _ _ _

theorem vrank_ιT (d : ℤ) (k : ℕ) (P : YT d k) : vrank (ιT d k P) = d := by
  change vrank (stgT (aT d k) ⟨nT d k, _⟩) = d
  rw [vrank_stgT]
  unfold aT nT
  push_cast
  omega

theorem ιT_disj (d d' : ℤ) (k k' : ℕ) (y : YT d k) (y' : YT d' k') (h : ιT d k y = ιT d' k' y') : d = d' := by
  rw [← vrank_ιT d k y, h, vrank_ιT]

/-- A singular simplex lifted to a stage at telescope level `aT d i`, rank `nT d i`, ambient `M`. -/
def LiftT (d : ℤ) (i M : ℕ) {K : Type} [TopologicalSpace K] (σ : C(K, Tel)) : Prop :=
  ∃ τ : C(K, Grass (nT d i) M), (inclStage (aT d i) (nT d i) M).comp τ = σ

theorem liftT_aG {K : Type} [TopologicalSpace K] {σ : C(K, Tel)} {d : ℤ} {i M : ℕ} (h : LiftT d i M σ) :
    LiftT d i (M + 1) σ := by
  obtain ⟨τ, rfl⟩ := h
  exact ⟨(aGc _ M).comp τ, by rw [← ContinuousMap.comp_assoc, inclStage_aG]⟩

theorem liftT_sG {K : Type} [TopologicalSpace K] {σ : C(K, Tel)} {d : ℤ} {i M : ℕ} (h : LiftT d i M σ) :
    LiftT d (i + 1) (M + 1) σ := by
  obtain ⟨τ, rfl⟩ := h
  refine ⟨(sGc (nT d i) M).comp τ, ?_⟩
  change (inclStage (aT d i + 1) (nT d i + 1) (M + 1)).comp ((sGc (nT d i) M).comp τ) = _
  rw [← ContinuousMap.comp_assoc, inclStage_sG]

theorem liftT_up {K : Type} [TopologicalSpace K] {σ : C(K, Tel)} {d : ℤ} {i M : ℕ} (h : LiftT d i M σ) :
    ∀ M', M ≤ M' → LiftT d i M' σ := by
  intro M' hM
  induction M', hM using Nat.le_induction with
  | base => exact h
  | succ M' _ ih => exact liftT_aG ih

theorem liftT_shift {K : Type} [TopologicalSpace K] {σ : C(K, Tel)} {d : ℤ} {i M : ℕ} (h : LiftT d i M σ)
    (t : ℕ) : LiftT d (i + t) (M + t) σ := by
  induction t with
  | zero => exact h
  | succ t ih => exact liftT_sG ih

theorem liftT_chain {K : Type} [TopologicalSpace K] {σ : C(K, Tel)} {d : ℤ} {i M : ℕ} (h : LiftT d i M σ) :
    ∃ k, LiftT d k (2 * k) σ :=
  ⟨i + (M - 2 * i), liftT_up (liftT_shift h (M - 2 * i)) (2 * (i + (M - 2 * i))) (by omega)⟩

/-- **Every singular simplex of `T` factors through a chain stage.** -/
theorem exists_lift_T (U : SimplexCategoryᵒᵖ) (σ : C(Dlt U, Tel)) :
    ∃ (d : ℤ) (k : ℕ) (τ : C(Dlt U, YT d k)), (ιT d k).hom.comp τ = σ := by
  have : CompactSpace (Dlt U) := isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (U.unop.len + 1)))
  have : PreconnectedSpace (Dlt U) := Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have : Nonempty (Dlt U) := ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩
  obtain ⟨a, n, N, g, hg⟩ := exists_stage_rep σ
  generalize hd : (n : ℤ) - a = d
  obtain ⟨i, rfl, rfl⟩ : ∃ i, a = (-d).toNat + i ∧ n = d.toNat + i :=
    ⟨a - (-d).toNat, by omega, by omega⟩
  have h0 : LiftT d i N σ := ⟨g, hg.symm⟩
  obtain ⟨k, τ, hτ⟩ := liftT_chain h0
  exact ⟨d, k, τ, hτ⟩

/-! ### The chain maps on singular complexes -/

instance mono_eT (d : ℤ) (k : ℕ) : Mono (TopCat.toSSet.map (eT d k)) :=
  mono_toSSet_map _ fun P Q h => ιT_injective d k (by
    rw [← ιT_eT d k]
    exact congrArg (ιT d (k + 1)) h)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
