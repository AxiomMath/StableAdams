module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.SingularSelfMap
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.StageHomotopyExtension
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity, gluing and strictification on the chain stages of the telescope `T`

* **`tel_continuous_of_stage`**, **`tel_prod_continuous_of_stage`**: a map out of `T` (resp. `T × L`, `L` locally
  compact) is continuous once it is continuous on every chain stage `G(d⁺ + k, 2k)` (final topology
  `Union.continuous_of_stg`, `continuous_of_stg_prod'`, through every finite stage `(a, n, N)` of both unions and the
  chain lifting `liftT_chain`);
* `stage_point_lift`, `glueTelFun`, **`glueTel`**, `glueTel_ιT`: strictly compatible continuous stage maps glue to a
  continuous map on `T`;
* **`exists_strict_top`**: continuous maps on a chain of spaces, compatible up to homotopy along maps having the homotopy
  extension property, are homotopic to strictly compatible maps;
* `chainHEP_eT`: the chain maps `eT` have the homotopy extension property `ChainHEP` into any
  space (`eT_htp_extend_cont`).
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Continuity from the chain stages -/

/-- Every finite stage `(a, n, N)` of `T` factors continuously through a chain stage. -/
theorem stage_chain_lift (a n N : ℕ) :
    ∃ (d : ℤ) (k : ℕ) (τ : C(Grass n N, YT d k)), (ιT d k).hom.comp τ = inclStage a n N := by
  generalize hd : (n : ℤ) - a = d
  obtain ⟨i, rfl, rfl⟩ : ∃ i, a = (-d).toNat + i ∧ n = d.toNat + i :=
    ⟨a - (-d).toNat, by omega, by omega⟩
  have h0 : LiftT d i N (inclStage (aT d i) (nT d i) N) := ⟨ContinuousMap.id _, rfl⟩
  obtain ⟨k, τ, hτ⟩ := liftT_chain h0
  exact ⟨d, k, τ, hτ⟩

/-- **A map out of `T` is continuous once it is continuous on every chain stage.** -/
theorem tel_continuous_of_stage {Y : Type*} [TopologicalSpace Y] {G : Tel → Y}
    (h : ∀ d k, Continuous (G ∘ (ιT d k).hom)) : Continuous G := by
  refine Union.continuous_of_stg _ fun a => continuous_sigma fun n => Union.continuous_of_stg _ fun N => ?_
  obtain ⟨d, k, τ, hτ⟩ := stage_chain_lift a n N
  refine ((h d k).comp τ.continuous).congr fun P => ?_
  change G ((ιT d k).hom (τ P)) = G (inclStage a n N P)
  rw [← hτ]
  rfl

/-- **A map out of `T × L` (`L` locally compact) is continuous once it is continuous on every chain stage `× L`.** -/
theorem tel_prod_continuous_of_stage {L Y : Type*} [TopologicalSpace L] [LocallyCompactSpace L]
    [TopologicalSpace Y] {G : Tel × L → Y}
    (h : ∀ d k, Continuous fun p : YT d k × L => G ((ιT d k).hom p.1, p.2)) : Continuous G := by
  refine Union.continuous_of_stg_prod' _ fun a => ?_
  have hs : Continuous fun p : (Σ n, Ginf n) × L => G (stgT a p.1, p.2) := by
    let e := Homeomorph.sigmaProdDistrib (X := fun n => Ginf n) (Y := L)
    have hσ : Continuous fun q : Σ n, Ginf n × L => G (stgT a ⟨q.1, q.2.1⟩, q.2.2) := by
      refine continuous_sigma fun n => Union.continuous_of_stg_prod' _ fun N => ?_
      obtain ⟨d, k, τ, hτ⟩ := stage_chain_lift a n N
      refine ((h d k).comp ((τ.continuous.comp continuous_fst).prodMk continuous_snd)).congr fun p => ?_
      change G ((ιT d k).hom (τ p.1), p.2) = G (inclStage a n N p.1, p.2)
      rw [← hτ]
      rfl
    refine (hσ.comp e.continuous).congr ?_
    rintro ⟨⟨n, P⟩, l⟩
    rfl
  exact hs

/-! ### Gluing strictly compatible stage maps -/

/-- Every point of `T` lies in a chain stage. -/
theorem stage_point_lift (z : Tel) : ∃ (d : ℤ) (k : ℕ) (y : YT d k), (ιT d k).hom y = z := by
  obtain ⟨d, k, τ, hτ⟩ := exists_lift_T (Opposite.op (SimplexCategory.mk 0)) (ContinuousMap.const _ z)
  let z₀ : Dlt (Opposite.op (SimplexCategory.mk 0)) := ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩
  exact ⟨d, k, τ z₀, congrArg (fun F => F z₀) hτ⟩

section Glue

variable {Y : Type*} [TopologicalSpace Y] (g : ∀ d k, C(YT d k, Y))
  (hg : ∀ d k, (g d (k + 1)).comp (eT d k).hom = g d k)

include hg in
theorem glue_reach (d : ℤ) (k : ℕ) (y : YT d k) :
    ∀ M, k ≤ M → ∃ yM : YT d M, (ιT d M).hom yM = (ιT d k).hom y ∧ g d M yM = g d k y := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => exact ⟨y, rfl, rfl⟩
  | succ M _ ih =>
    obtain ⟨yM, h1, h2⟩ := ih
    refine ⟨(eT d M).hom yM, ?_, ?_⟩
    · rw [← h1, ← ContinuousMap.comp_apply, ← TopCat.hom_comp, ιT_eT]
    · rw [← h2, ← hg d M]
      rfl

include hg in
theorem glue_indep (d d' : ℤ) (k k' : ℕ) (y : YT d k) (y' : YT d' k') (h : (ιT d k).hom y = (ιT d' k').hom y') :
    g d k y = g d' k' y' := by
  obtain rfl : d = d' := ιT_disj d d' k k' y y' h
  obtain ⟨y₁, h₁, e₁⟩ := glue_reach g hg d k y (max k k') (le_max_left _ _)
  obtain ⟨y₂, h₂, e₂⟩ := glue_reach g hg d k' y' (max k k') (le_max_right _ _)
  have : y₁ = y₂ := ιT_injective d _ (h₁.trans (h.trans h₂.symm))
  rw [← e₁, ← e₂, this]

/-- The glued function on `T`. -/
def glueTelFun (z : Tel) : Y :=
  g (stage_point_lift z).choose (stage_point_lift z).choose_spec.choose
    (stage_point_lift z).choose_spec.choose_spec.choose

include hg in
theorem glueTelFun_ιT (d : ℤ) (k : ℕ) (y : YT d k) : glueTelFun g ((ιT d k).hom y) = g d k y :=
  glue_indep g hg _ _ _ _ _ _ (stage_point_lift _).choose_spec.choose_spec.choose_spec

/-- **Strictly compatible continuous stage maps glue to a continuous map on `T`.** -/
def glueTel : C(Tel, Y) :=
  ⟨glueTelFun g, tel_continuous_of_stage fun d k => (g d k).continuous.congr fun y =>
    (glueTelFun_ιT g hg d k y).symm⟩

theorem glueTel_ιT (d : ℤ) (k : ℕ) : (glueTel g hg).comp (ιT d k).hom = g d k :=
  ContinuousMap.ext fun y => glueTelFun_ιT g hg d k y

end Glue

/-! ### Continuous strictification along a chain -/

section Strict

variable {X : ℕ → Type*} [∀ k, TopologicalSpace (X k)] {Y : Type*} [TopologicalSpace Y]

/-- The homotopy extension property of a chain map, in the form produced by `eT_htp_extend_cont`. -/
def ChainHEP (e : ∀ k, C(X k, X (k + 1))) (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ k (h : C(X k × I, Y)) (F : C(X (k + 1), Y)), (∀ P, F (e k P) = h (P, 0)) →
    ∃ H : C(X (k + 1) × I, Y), (∀ P t, H (e k P, t) = h (P, t)) ∧ ∀ x, H (x, 0) = F x

theorem strict_step (e : ∀ k, C(X k, X (k + 1))) (hext : ChainHEP e Y) (f : ∀ k, C(X k, Y))
    (hf : ∀ k, ((f (k + 1)).comp (e k)).Homotopic (f k)) (k : ℕ) (gk : C(X k, Y)) (hk : (f k).Homotopic gk) :
    ∃ g' : C(X (k + 1), Y), (f (k + 1)).Homotopic g' ∧ g'.comp (e k) = gk := by
  obtain ⟨Hh⟩ := (hf k).trans hk
  let h : C(X k × I, Y) := ⟨fun p => Hh (p.2, p.1), Hh.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  obtain ⟨H, h1, h0⟩ := hext k h (f (k + 1)) fun P => (Hh.apply_zero P).symm
  let g' : C(X (k + 1), Y) := ⟨fun x => H (x, 1), H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  refine ⟨g', ⟨⟨⟨fun p => H (p.2, p.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩,
    fun x => h0 x, fun x => rfl⟩⟩, ContinuousMap.ext fun P => ?_⟩
  change H (e k P, 1) = gk P
  rw [h1]
  exact Hh.apply_one P

/-- The strictified maps. -/
def strictTopSeq (e : ∀ k, C(X k, X (k + 1))) (hext : ChainHEP e Y) (f : ∀ k, C(X k, Y))
    (hf : ∀ k, ((f (k + 1)).comp (e k)).Homotopic (f k)) (k : ℕ) : {g : C(X k, Y) // (f k).Homotopic g} :=
  Nat.rec (motive := fun k => {g : C(X k, Y) // (f k).Homotopic g}) ⟨f 0, ContinuousMap.Homotopic.refl _⟩
    (fun k p => ⟨(strict_step e hext f hf k p.1 p.2).choose, (strict_step e hext f hf k p.1 p.2).choose_spec.1⟩) k

/-- **Continuous strictification along a chain with the homotopy extension property.** -/
theorem exists_strict_top (e : ∀ k, C(X k, X (k + 1))) (hext : ChainHEP e Y) (f : ∀ k, C(X k, Y))
    (hf : ∀ k, ((f (k + 1)).comp (e k)).Homotopic (f k)) :
    ∃ g : ∀ k, C(X k, Y), (∀ k, (g (k + 1)).comp (e k) = g k) ∧ ∀ k, (f k).Homotopic (g k) :=
  ⟨fun k => (strictTopSeq e hext f hf k).1,
    fun k => (strict_step e hext f hf k (strictTopSeq e hext f hf k).1 (strictTopSeq e hext f hf k).2).choose_spec.2,
    fun k => (strictTopSeq e hext f hf k).2⟩

end Strict

/-! ### The homotopy extension property of the chain maps -/

/-- The chain maps `eT` have the homotopy extension property, into any space. -/
theorem chainHEP_eT (d : ℤ) (Y : Type*) [TopologicalSpace Y] : ChainHEP (fun k => (eT d k).hom) Y :=
  fun k h F hc => eT_htp_extend_cont (nT d k) (2 * k) h F hc

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
