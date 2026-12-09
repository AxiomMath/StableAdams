module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LineAction
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The group-completion statement for the telescope subcategory, in sequential-colimit form

* **`stageT_line_zero`**, **`tLeg_line_all`**: every stage (including stage `0`, the strict unit) intertwines the
  lines strictly; **`tLine_tLeg_succ`**, **`tLine_pow_tLeg`**: `tLine^k ∘ tLeg k = tLeg 0`;
* **`tLineH_bijective_of_tDesc`**: if the comparison `tDesc q : H_q(Sing T) → H_q(B_sing 𝒯)` is bijective, the line
  acts bijectively on `H_q(B_sing 𝒯)`;
* **`tDesc_bijective_iff`**: `tDesc q` is bijective **iff** the line acts bijectively on `H_q(B_sing 𝒯)` and the
  unit `tLeg 0 : H_q(B_sing 𝒰) → H_q(B_sing 𝒯)` satisfies the two sequential-colimit conditions (every class is a
  line-translate of a unit image; unit-equal classes agree after finitely many lines). This is the
  group-completion statement for `𝒯`; bijectivity of the line is part of its content.
-/

noncomputable section

open CategoryTheory Limits Polynomial Module StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Stage `0` intertwines the lines strictly.** -/
theorem stageT_line_zero : (trU 1).comp (stageT 0) = (stageT 0).comp lineTF := by
  have e : (trU 1).comp (stageF 0) = (stageF 0).comp (trF (1, 0)) := by
    rw [stageF_zero]; exact unitA_trU
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => Subtype.ext ?_)
  · have h := congrArg (fun F : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat =>
      F.obMap a) e
    exact h
  · have h := congrArg (fun F : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat =>
      F.morMap f) e
    exact h

theorem tLeg_line_zero (q : ℕ) : tLeg q 0 ∘ₗ uLineHq q = tLineH q ∘ₗ tLeg q 0 := by
  have e := congrArg (fun Φ => SSet.homologyMap (ContArrowFunctor.singNerveMap Φ) (ModuleCat.of ℤ ℤ) q)
    stageT_line_zero
  simp only [ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp] at e
  exact congrArg ModuleCat.Hom.hom e

theorem tLeg_line_all (q k : ℕ) : tLeg q k ∘ₗ uLineHq q = tLineH q ∘ₗ tLeg q k := by
  cases k with
  | zero => exact tLeg_line_zero q
  | succ k => exact tLeg_line q k

theorem tLine_tLeg_succ (q k : ℕ) : tLineH q ∘ₗ tLeg q (k + 1) = tLeg q k :=
  (tLeg_line_all q (k + 1)).symm.trans (tLeg_succ q k).symm

theorem tLine_pow_tLeg (q k : ℕ) (x : HU q) : (tLineH q ^ k) (tLeg q k x) = tLeg q 0 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, ← LinearMap.comp_apply (tLineH q), tLine_tLeg_succ, ih]

theorem lineTelH_bijective (q : ℕ) : Function.Bijective (lineTelH q) := (seqData_uLine q).2.1

theorem pow_injective_of {N : Type} [AddCommGroup N] [Module ℤ N] {ψ : N →ₗ[ℤ] N} (h : Function.Bijective ψ)
    (k : ℕ) {a b : N} (e : (ψ ^ k) a = (ψ ^ k) b) : a = b := by
  rw [Module.End.pow_apply, Module.End.pow_apply] at e
  exact (h.iterate k).1 e

theorem pow_surjective_of {N : Type} [AddCommGroup N] [Module ℤ N] {ψ : N →ₗ[ℤ] N} (h : Function.Bijective ψ)
    (k : ℕ) (b : N) : ∃ a, (ψ ^ k) a = b := by
  obtain ⟨a, ha⟩ := (h.iterate k).2 b
  exact ⟨a, by rw [Module.End.pow_apply]; exact ha⟩

/-- **Bijectivity of the comparison forces the line to act bijectively on `H_q(B_sing 𝒯)`.** -/
theorem tLineH_bijective_of_tDesc (q : ℕ) (h : Function.Bijective (tDesc q)) : Function.Bijective (tLineH q) := by
  constructor
  · intro a b hab
    obtain ⟨y, rfl⟩ := h.2 a
    obtain ⟨y', rfl⟩ := h.2 b
    rw [← tDesc_line, ← tDesc_line] at hab
    exact congrArg (tDesc q) ((lineTelH_bijective q).1 (h.1 hab))
  · intro c
    obtain ⟨y, rfl⟩ := h.2 c
    obtain ⟨y', rfl⟩ := (lineTelH_bijective q).2 y
    exact ⟨tDesc q y', (tDesc_line q y').symm⟩

/-- **theorem for `𝒯` in sequential-colimit form.** -/
theorem tDesc_bijective_iff (q : ℕ) :
    Function.Bijective (tDesc q) ↔
      Function.Bijective (tLineH q) ∧ (∀ z, ∃ k x, (tLineH q ^ k) z = tLeg q 0 x) ∧
        (∀ x x', tLeg q 0 x = tLeg q 0 x' → ∃ k, (uLineH q ^ k) x = (uLineH q ^ k) x') := by
  have hS := seqData_uLine q
  constructor
  · intro h
    refine ⟨tLineH_bijective_of_tDesc q h, fun z => ?_, fun x x' hx => ?_⟩
    · obtain ⟨y, rfl⟩ := h.2 z
      obtain ⟨k, x, hx⟩ := hS.2.2.1 y
      exact ⟨k, x, by rw [← tDesc_line_pow, hx, tDesc_unit]⟩
    · have e : tDesc q (uLineLoc q x) = tDesc q (uLineLoc q x') := by rw [tDesc_unit, tDesc_unit, hx]
      exact hS.2.2.2 x x' (h.1 e)
  · rintro ⟨hl, hs, hi⟩
    constructor
    · intro y y' hyy
      obtain ⟨k, x, hx⟩ := hS.2.2.1 y
      obtain ⟨j, x', hx'⟩ := hS.2.2.1 y'
      have h1 := pow_shift hS hx j
      have h2 := pow_shift hS hx' k
      rw [Nat.add_comm j k] at h2
      rw [tDesc_spec q h1, tDesc_spec q h2] at hyy
      have e := congrArg (tLineH q ^ (k + j)) hyy
      rw [tLine_pow_tLeg, tLine_pow_tLeg] at e
      obtain ⟨m, hm⟩ := hi _ _ e
      have g1 := pow_shift hS h1 m
      have g2 := pow_shift hS h2 m
      exact pow_injective_of hS.2.1 (k + j + m) (g1.trans ((congrArg (uLineLoc q) hm).trans g2.symm))
    · intro z
      obtain ⟨k, x, hx⟩ := hs z
      obtain ⟨y, hy⟩ := pow_surjective_of hS.2.1 k (uLineLoc q x)
      refine ⟨y, pow_injective_of hl k ?_⟩
      rw [← tDesc_line_pow, hy, tDesc_unit, hx]

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
