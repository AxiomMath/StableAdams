module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Connected
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The negative stable homotopy groups of `∇ B` vanish

For `∇` (`nablaFunctor`) and the
sequential stable homotopy groups (`Spectrum.stableHomotopyGroup`, the colimit over the fixed suspension
transitions):

* `pi1_subsingleton_of_loop`: a path-connected based loop space `Path y y` has trivial `π₁(Y, y)`;
* `pi1_succ_subsingleton`, **`lowHomotopy_subsingleton`**: explicit level connectivity — for a positive
  `Ω`-spectrum with path-connected positive levels, `π_{j+1}(|E_m|) = 0` whenever `j + 2 ≤ m` (the loop
  adjoint at level `m ≥ 1` and the bijective positive suspension maps `bijective_suspMap_pos`);
* `stableS0_neg`, **`stable_neg_subsingleton`**: the integer-shift colimit argument — for `q < 0` every term
  `π_{s₀+k+2}(|E_{n₀+k}|)` of the stable diagram lies below the connectivity bound, so the colimit vanishes;
* **`nabla_stable_neg_subsingleton`**: for every reduced special Γ-space `B`, every negative
  sequential stable homotopy group of `∇ B` vanishes (`∇ B` is a positive `Ω`-spectrum,
  `nabla_isPositiveOmegaSpectrum`, with path-connected positive levels,
  `PositiveLevelStableEquivalence.nabla_connected`).
-/

open CategoryTheory Limits Opposite Simplicial Topology unitInterval
open scoped Topology.Homotopy
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

universe u

noncomputable section

namespace StableAdams.SegalSphereSpectrum

/-- **If the loop space `Path y y` is path-connected, then `π₁(Y, y)` is trivial.** -/
lemma pi1_subsingleton_of_loop {Y : Type*} [TopologicalSpace Y] (y : Y)
    (h : Subsingleton (ZerothHomotopy (Path y y))) : Subsingleton (HomotopyGroup (Fin 1) Y y) := by
  constructor
  intro a b
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  apply Quotient.sound
  set γp := genLoopEquivOfUnique (Fin 1) p
  set γq := genLoopEquivOfUnique (Fin 1) q
  have hj : Joined γp γq := Quotient.exact (@Subsingleton.elim (ZerothHomotopy (Path y y)) h
    (Quotient.mk _ γp) (Quotient.mk _ γq))
  let Γ := hj.somePath
  have hy1 : ∀ z : I^(Fin 1), z = fun _ => z 0 := fun z => funext fun i => by rw [Subsingleton.elim i 0]
  refine ⟨{ toFun := fun ty => Γ ty.1 (ty.2 0)
            continuous_toFun := (Γ.continuous.comp continuous_fst).eval ((continuous_apply 0).comp continuous_snd)
            map_zero_left := fun z => ?_
            map_one_left := fun z => ?_
            prop' := fun t z hz => ?_ }⟩
  · change Γ 0 (z 0) = p z
    rw [Γ.source]
    change p (fun _ => z 0) = p z
    rw [← hy1 z]
  · change Γ 1 (z 0) = q z
    rw [Γ.target]
    change q (fun _ => z 0) = q z
    rw [← hy1 z]
  · obtain ⟨i, hi⟩ := hz
    rw [Subsingleton.elim i 0] at hi
    change Γ t (z 0) = p z
    rw [GenLoop.boundary p z ⟨0, hi⟩]
    rcases hi with h0 | h1
    · rw [h0]; exact (Γ t).source
    · rw [h1]; exact (Γ t).target

section Conn
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

variable {E : Spectrum.{u}}

/-- **Level `m + 1` is simply connected** when level `m ≥ 1` is path-connected (positive `Ω`-spectrum). -/
lemma pi1_succ_subsingleton (hE : IsPositiveOmegaSpectrum E) (m : ℕ) (hm : 1 ≤ m)
    (hc : Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (E.E m)|)) :
    Subsingleton (HomotopyGroup (Fin 1) |PtSSet.toSSet.obj (E.E (m + 1))| (E.rb (m + 1))) := by
  refine pi1_subsingleton_of_loop _ ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := (hE m hm).1.2 a
  obtain ⟨b', rfl⟩ := (hE m hm).1.2 b
  rw [Subsingleton.elim a' b']

/-- **Level connectivity**: `π_{j+1}(|E_m|) = 0` for `j + 2 ≤ m`, for a positive `Ω`-spectrum with
path-connected positive levels. -/
theorem lowHomotopy_subsingleton (hE : IsPositiveOmegaSpectrum E)
    (hc : ∀ m, 1 ≤ m → Subsingleton (ZerothHomotopy |PtSSet.toSSet.obj (E.E m)|)) :
    ∀ j m, j + 2 ≤ m → Subsingleton (HomotopyGroup (Fin (j + 1)) |PtSSet.toSSet.obj (E.E m)| (E.rb m)) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact pi1_succ_subsingleton hE m' (by omega) (hc m' (by omega))
  | succ j ih =>
    intro m hm
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have := ih n (by omega)
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := (bijective_suspMap_pos hE n j (by omega)).2 a
    obtain ⟨b', rfl⟩ := (bijective_suspMap_pos hE n j (by omega)).2 b
    rw [Subsingleton.elim a' b']

lemma stableS0_neg {q : ℤ} (hq : q < 0) : stableS0 q + 3 ≤ stableN0 q := by
  unfold stableS0 stableN0
  omega

/-- **Every negative sequential stable homotopy group vanishes** for a spectrum whose levels satisfy the
connectivity estimate. -/
theorem stable_neg_subsingleton
    (hlow : ∀ j m, j + 2 ≤ m → Subsingleton (HomotopyGroup (Fin (j + 1)) |PtSSet.toSSet.obj (E.E m)| (E.rb m)))
    (q : ℤ) (hq : q < 0) : Subsingleton (E.stableHomotopyGroup q) := by
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget AddCommGrpCat.{u}) :=
    preservesSmallestFilteredColimits_of_preservesFilteredColimits _
  have hobj : ∀ k, Subsingleton ((E.stableDiagram q).obj k) := fun k => by
    have h := hlow (stableS0 q + k + 1) (stableN0 q + k) (by have := stableS0_neg hq; omega)
    exact h
  have hzero : ∀ x : E.stableHomotopyGroup q, x = 0 := fun x => by
    obtain ⟨k, a, rfl⟩ := Concrete.colimit_exists_rep (E.stableDiagram q) x
    rw [@Subsingleton.elim _ (hobj k) a 0]
    exact map_zero _
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end Conn

/-- **Clause 1 of `special-gamma-connective-spectrum-recognition`**: for every reduced special Γ-space `B`,
every negative sequential stable homotopy group of the actual `∇ B` vanishes. -/
theorem nabla_stable_neg_subsingleton (B : GammaSpace.{u}) (hB : B.IsSpecial) (q : ℤ) (hq : q < 0) :
    Subsingleton ((nablaFunctor.obj B).stableHomotopyGroup q) :=
  stable_neg_subsingleton (lowHomotopy_subsingleton (SegalSpectrification.nabla_isPositiveOmegaSpectrum B hB)
    (fun m hm => PositiveLevelStableEquivalence.nabla_connected B m hm)) q hq

end StableAdams.SegalSphereSpectrum
