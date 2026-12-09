module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Basic
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.ExtensionCell
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending disk families over the stages of `L_S X`

Disk families extend
successively over the stages of `L_S X`: choose extensions for the discrete collection of attached
cells and glue by the quotient property; at a limit use the colimit property. Thus all
disk-boundary lifts exist.

Everything is stated for ordinary products with the compact cube `I^m`, so no hypothesis on `X`
is needed: `T(Y) × I^m` and `L_S X × I^m` carry the quotient topologies of
`(Y ⊔ ⊔ B_c) × I^m` and `(⊔_r X_r) × I^m` (`I^m` is locally compact), which is used through the
exponential law `C(W × I^m, Z) ≃ C(W, C(I^m, Z))`.

* `tstep_family_ext`: one attachment step `Y → T(Y)`;
* `exists_family_ext`: the full extension along `η_X : X → L_S X`, for every pointed `X`.
-/

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.SphereDegree

noncomputable section

universe u x

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

variable (S : Submonoid ℤ) {Z : Type x} [TopologicalSpace Z] (z₀ : Z)

/-- **One attachment step.** If `Z` is `S`-local in higher degrees, then for any pointed `(Y, y₀)`
a continuous `H : Y × I^m → Z` sending `{y₀} × I^m` to `z₀`, and a continuous
`G : T(Y) × ∂I^m → Z` agreeing with it on `Y × ∂I^m`, extend to a continuous
`F : T(Y) × I^m → Z`. -/
theorem tstep_family_ext (hZ : IsSLocalHigh S z₀) {Y : Type u} [TopologicalSpace Y] (y₀ : Y)
    (m : ℕ) (G : C(T.{u} S y₀ × cubeBoundary m, Z)) (H : C(Y × Cube m, Z))
    (hH : ∀ t, H (y₀, t) = z₀)
    (hGH : ∀ (y : Y) (t : cubeBoundary m), H (y, t.1) = G (tIncl.{u} S y₀ y, t)) :
    ∃ F : C(T.{u} S y₀ × Cube m, Z), (∀ y t, F (tIncl.{u} S y₀ y, t) = H (y, t)) ∧
      ∀ p (t : cubeBoundary m), F (p, t.1) = G (p, t) := by
  have hcell : ∀ c : CellIdx.{u} S y₀, ∃ F : C(JIdx.Bj.{u} c.1 × Cube m, Z),
      (∀ a t, F (J.{u} S c.1 a, t) = H (c.2.1 a, t)) ∧
        ∀ b (t : cubeBoundary m), F (b, t.1) = G (tCell.{u} S y₀ c b, t) := by
    intro c
    refine cell_family_ext.{u} S z₀ hZ c.1 m
      (G.comp ((tCell.{u} S y₀ c).prodMap (ContinuousMap.id _)))
      (H.comp (c.2.1.prodMap (ContinuousMap.id _))) (fun t => ?_) (fun a t => ?_)
    · exact (congrArg (fun y => H (y, t)) c.2.2.1).trans (hH t)
    · exact (hGH (c.2.1 a) t).trans
        (congrArg (fun q => G (q, t)) (tCell_J.{u} S y₀ c a).symm)
  choose Fc hFcJ hFcB using hcell
  let g : C(Y, C(Cube m, Z)) := H.curry
  let h : ∀ c : CellIdx.{u} S y₀, C(JIdx.Bj.{u} c.1, C(Cube m, Z)) := fun c => (Fc c).curry
  have hc : ∀ (c : CellIdx.{u} S y₀) (z : JIdx.A.{u} c.1), h c (J.{u} S c.1 z) = g (c.2.1 z) :=
    fun c z => ContinuousMap.ext fun t => hFcJ c z t
  refine ⟨(tDesc.{u} S y₀ g h hc).uncurry, fun y t => rfl, fun p t => ?_⟩
  induction p using Quot.ind with | mk p => ?_
  rcases p with y | ⟨c, b⟩
  · exact hGH y t
  · exact hFcB c b t

section Stages

variable (X : PtSp.{u}) (m : ℕ) (G : C(LS.{u} S X × cubeBoundary m, Z))

/-- The admissible partial extensions over the stage `X_r`: pointed, and agreeing with `G` over
`X_r × ∂I^m`. -/
def Good (r : ℕ) : Type _ :=
  {F : C(Xr.{u} S X r × Cube m, Z) // (∀ t, F ((stageSp.{u} S X r).base, t) = z₀) ∧
    ∀ y (t : cubeBoundary m), F (y, t.1) = G (lsStage.{u} S X r y, t)}

variable {S z₀ X m G}

/-- One step of the stagewise extension: an admissible extension over `X_{r+1}` restricting to the
given one over `X_r`. -/
theorem exists_good_succ (hZ : IsSLocalHigh S z₀) {r : ℕ} (F : Good.{u} S z₀ X m G r) :
    ∃ F' : Good.{u} S z₀ X m G (r + 1),
      ∀ y t, F'.1 (stageIncl.{u} S X r y, t) = F.1 (y, t) := by
  have hc : ∀ (y : Xr.{u} S X r) (t : cubeBoundary m), F.1 (y, t.1) =
      G (lsStage.{u} S X (r + 1) (stageIncl.{u} S X r y), t) := fun y t =>
    (F.2.2 y t).trans (congrArg (fun q => G (q, t))
      (DFunLike.congr_fun (lsStage_comp_stageIncl.{u} S X r) y).symm)
  obtain ⟨F', hF'i, hF'b⟩ := tstep_family_ext.{u} S z₀ hZ (stageSp.{u} S X r).base m
    (G.comp ((lsStage.{u} S X (r + 1)).prodMap (ContinuousMap.id _))) F.1 F.2.1 hc
  exact ⟨⟨F', fun t => (hF'i _ t).trans (F.2.1 t), fun y t => hF'b y t⟩, hF'i⟩

/-- The chosen successor extension. -/
def goodSucc (hZ : IsSLocalHigh S z₀) {r : ℕ} (F : Good.{u} S z₀ X m G r) :
    Good.{u} S z₀ X m G (r + 1) :=
  (exists_good_succ.{u} hZ F).choose

theorem goodSucc_spec (hZ : IsSLocalHigh S z₀) {r : ℕ} (F : Good.{u} S z₀ X m G r) (y) (t) :
    (goodSucc.{u} hZ F).1 (stageIncl.{u} S X r y, t) = F.1 (y, t) :=
  (exists_good_succ.{u} hZ F).choose_spec y t

/-- The stagewise extensions, by recursion. -/
def goodSeq (hZ : IsSLocalHigh S z₀) (F₀ : Good.{u} S z₀ X m G 0) :
    ∀ r, Good.{u} S z₀ X m G r
  | 0 => F₀
  | r + 1 => goodSucc.{u} hZ (goodSeq hZ F₀ r)

end Stages

/-- **Disk-family extension along `η_X`.** If `Z` is `S`-local in higher degrees, then for any
pointed space `X` and `m ≥ 0`, a continuous `H : X × I^m → Z` sending `{x₀} × I^m` to `z₀`, and a
continuous `G : L_S X × ∂I^m → Z` agreeing with it along `η_X` on `X × ∂I^m`, extend to a
continuous `F : L_S X × I^m → Z` (which is then pointed on `{*} × I^m`). -/
theorem exists_family_ext (hZ : IsSLocalHigh S z₀) (X : PtSp.{u}) (m : ℕ)
    (G : C(LS.{u} S X × cubeBoundary m, Z)) (H : C(X.carrier × Cube m, Z))
    (hH : ∀ t, H (X.base, t) = z₀)
    (hGH : ∀ (x : X.carrier) (t : cubeBoundary m), H (x, t.1) = G (eta.{u} S X x, t)) :
    ∃ F : C(LS.{u} S X × Cube m, Z), (∀ x t, F (eta.{u} S X x, t) = H (x, t)) ∧
      (∀ p (t : cubeBoundary m), F (p, t.1) = G (p, t)) ∧
      ∀ t, F (lsBase.{u} S X, t) = z₀ := by
  let F₀ : Good.{u} S z₀ X m G 0 := ⟨H, hH, hGH⟩
  let seq := goodSeq.{u} hZ F₀
  let g : ∀ r, C(Xr.{u} S X r, C(Cube m, Z)) := fun r => (seq r).1.curry
  have hg : ∀ r z, g (r + 1) (stageIncl.{u} S X r z) = g r z :=
    fun r z => ContinuousMap.ext fun t => goodSucc_spec.{u} hZ (seq r) z t
  let F : C(LS.{u} S X × Cube m, Z) := (CWHEP.colimDesc (stageIncl.{u} S X) g hg).uncurry
  have hF : ∀ r y t, F (lsStage.{u} S X r y, t) = (seq r).1 (y, t) := fun r y t => rfl
  refine ⟨F, fun x t => hF 0 x t, fun p t => ?_, fun t => (hF 0 X.base t).trans (hH t)⟩
  obtain ⟨r, y, rfl⟩ := CWHEP.stage_surjective (stageIncl.{u} S X) p
  exact (hF r y t.1).trans ((seq r).2.2 y t)

end StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality
