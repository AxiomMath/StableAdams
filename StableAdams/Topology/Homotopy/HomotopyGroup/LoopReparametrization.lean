module

public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homotopy invariance of induced maps on homotopy groups; reparametrized loops

* **`hgMap_eq_of_homotopy`**: based maps `g₀, g₁ : C(X, Y)` joined by a homotopy through based maps
  induce the same map `π_N(X, x) → π_N(Y, y)`;
* `reparamC f`: precomposition of based loops with an endpoint-fixing `f : C(I, I)`;
  **`hgMap_reparamC`**: it induces the identity on every `π_N(Ω Y, refl)` (straight-line homotopy of
  parameters to the identity);
* `collapseI s`: `t ↦ min(s t, 1)` (the parameter of the realized polygon collapse `a_s`);
  **`hgMap_collapse`**: loop precomposition with it induces the identity.
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- **Based-homotopic maps induce the same map on homotopy groups.** -/
theorem hgMap_eq_of_homotopy {N : Type*} (g₀ g₁ : C(X, Y)) (hg₀ : g₀ x = y) (hg₁ : g₁ x = y)
    (H : C(I × X, Y)) (h0 : ∀ z, H (0, z) = g₀ z) (h1 : ∀ z, H (1, z) = g₁ z)
    (hb : ∀ τ, H (τ, x) = y) : hgMap (N := N) g₀ hg₀ = hgMap g₁ hg₁ := by
  funext a
  induction a using Quotient.inductionOn with
  | h p =>
    apply Quotient.sound
    change GenLoop.Homotopic _ _
    rw [homotopic_iff_joined]
    refine ⟨{ toFun := fun τ => ⟨⟨fun t => H (τ, p t), by fun_prop⟩, fun t ht => by
                change H (τ, p t) = y
                rw [GenLoop.boundary p t ht, hb]⟩
              continuous_toFun := ?_
              source' := ?_
              target' := ?_ }⟩
    · rw [continuous_genLoop_iff]
      exact H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
    · ext t; exact h0 _
    · ext t; exact h1 _

lemma hgMap_id {N : Type*} (a : HomotopyGroup N X x) :
    hgMap (ContinuousMap.id X) rfl a = a := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg hgMk (by ext t; rfl)

/-- Precomposition of based loops with an endpoint-fixing reparametrization. -/
def reparamC (y : Y) (f : C(I, I)) (h0 : f 0 = 0) (h1 : f 1 = 1) : C(Path y y, Path y y) where
  toFun γ := γ.reparam f f.continuous h0 h1
  continuous_toFun := by
    rw [← Path.continuous_uncurry_iff]
    exact continuous_eval.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))

lemma reparamC_refl (y : Y) (f : C(I, I)) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    reparamC y f h0 h1 (Path.refl y) = Path.refl y := by
  ext t; rfl

/-- The straight-line parameter homotopy from `f` to the identity. -/
def paramLine (f : C(I, I)) : C(I × I, I) :=
  ⟨fun p => Set.projIcc 0 1 zero_le_one ((1 - (p.1 : ℝ)) * f p.2 + p.1 * p.2), by fun_prop⟩

lemma paramLine_zero (f : C(I, I)) (h0 : f 0 = 0) (τ : I) : paramLine f (τ, 0) = 0 := by
  simp [paramLine, h0]

lemma paramLine_one (f : C(I, I)) (h1 : f 1 = 1) (τ : I) : paramLine f (τ, 1) = 1 := by
  simp [paramLine, h1]

/-- **Reparametrization induces the identity** on `π_N(Ω Y, refl)`. -/
theorem hgMap_reparamC {N : Type*} (f : C(I, I)) (h0 : f 0 = 0) (h1 : f 1 = 1)
    (a : HomotopyGroup N (Path y y) (Path.refl y)) :
    hgMap (reparamC y f h0 h1) (reparamC_refl y f h0 h1) a = a := by
  let H : C(I × Path y y, Path y y) :=
    ⟨fun p => p.2.reparam (fun t => paramLine f (p.1, t)) (by fun_prop) (paramLine_zero f h0 p.1)
      (paramLine_one f h1 p.1), by
      rw [← Path.continuous_uncurry_iff]
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        ((paramLine f).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  have e := hgMap_eq_of_homotopy (N := N) (reparamC y f h0 h1) (ContinuousMap.id _)
    (reparamC_refl y f h0 h1) rfl H
    (fun γ => by ext t; simp [H, reparamC, paramLine])
    (fun γ => by ext t; simp [H, paramLine])
    (fun τ => by ext t; rfl)
  rw [e]; exact hgMap_id a

/-- `t ↦ min(s t, 1)`, the parameter of the realized collapse `a_s`. -/
def collapseI (s : ℕ) : C(I, I) :=
  ⟨fun t => Set.projIcc 0 1 zero_le_one (s * t), by fun_prop⟩

lemma collapseI_zero (s : ℕ) : collapseI s 0 = 0 := by simp [collapseI]

lemma collapseI_one (s : ℕ) (hs : 0 < s) : collapseI s 1 = 1 := by
  simp only [collapseI, ContinuousMap.coe_mk, Set.Icc.coe_one, mul_one]
  exact Set.projIcc_of_right_le _ (by exact_mod_cast hs)

/-- **Loop precomposition with the collapse parameter induces the identity.** -/
theorem hgMap_collapse {N : Type*} (s : ℕ) (hs : 0 < s)
    (a : HomotopyGroup N (Path y y) (Path.refl y)) :
    hgMap (reparamC y (collapseI s) (collapseI_zero s) (collapseI_one s hs))
      (reparamC_refl y _ _ _) a = a :=
  hgMap_reparamC _ _ _ a

end

end StableAdams.ConnectiveComplexKTheory.SymStab
