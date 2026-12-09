/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.QuotientAlgebra.DirectImage
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Étale-local killing for recursively stratified local systems

* `npPush δ T F`: the coefficients of `F` on `{δ = 0}`, moved through a coordinate change `T` and pushed forward
  along the finite projection `AffPt(ℂ[x] ⧸ (T δ)) ⟶ AffPt ℂ[x₁, …, x_{m'}] ≅ ℂ^{m'}`;
* `ConsLoc p m F`: `F` is a `FrameLocSys` on `{δ ≠ 0}` for some `δ ≠ 0`, and for `m > 0`, after a coordinate change
  `T` putting `δ` in Noether position, `npPush δ T F` is again `ConsLoc` on `ℂ^{m-1}`;
* `IHk.mono`;
* `quotKillE_zero`: on `ℂ⁰`, `QuotKillE` holds vacuously for `δ ≠ 0`;
* **`etKill_of_consLoc`**: under `IHk p (m + 1)`, every `ConsLoc p m F` satisfies `EtKill F (n + 1)` for every `n`.
  The proof is by induction on `m`: `frameLocSys_etKill_of_quotKillE` handles `{δ ≠ 0}` and reduces to
  `QuotKillE` on `{δ = 0}`, which `quotKillE_of_coordChange_push` reduces to `EtKill` of `npPush δ T F` in
  dimension `m - 1`.

Showing that the actual `R^q σ_* k` is `ConsLoc` (the base-change identification of `npPush` with `R^q` of the
restricted curve family) is not proved here.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.EtaleHomotopyType.FiniteAnalytic MvPolynomial StableAdams.AlgebraicPermutativeCategories.HigherKilling


namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

set_option synthInstance.maxHeartbeats 400000 in
/-- The coefficients of `F` on `{δ = 0}`, moved through the coordinate change `T` and pushed forward along the
finite projection `AffPt(ℂ[x] ⧸ (T δ)) ⟶ AffPt ℂ[x₁, …, x_{m'}] ≅ ℂ^{m'}`. -/
def npPush {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
    (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ) (F : OSh (TopCat.of (Fin (m' + 1) → ℂ))) :
    OSh (TopCat.of (Fin m' → ℂ)) :=
  letI : Algebra (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
    (((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp (rename Fin.succ) :
      MvPolynomial (Fin m') ℂ →ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :
      MvPolynomial (Fin m') ℂ →+* MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}).toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin m') ℂ) (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ}) :=
    IsScalarTower.of_algebraMap_eq fun c => ((((Ideal.Quotient.mkₐ ℂ (Ideal.span {T δ})).comp
      (rename Fin.succ)).commutes c).symm)
  (oPull (polyHIso m').inv).obj ((oPush (ptHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m') ℂ)
    (MvPolynomial (Fin (m' + 1)) ℂ ⧸ Ideal.span {T δ})))).obj
      ((oPull (ptHom (quotCoordEquiv δ T : _ →ₐ[ℂ] _))).obj
        ((oPull (qMap δ (MvPolynomial (Fin (m' + 1)) ℂ))).obj
          ((oPull (zIncl (Bs := TopCat.of (Fin (m' + 1) → ℂ)) (zSet δ))).obj F))))

/-- **Recursively stratified local systems.** `F` on `ℂ^m` is a `FrameLocSys` on `{δ ≠ 0}` for some `δ ≠ 0`, and
(for `m > 0`) after a coordinate change `T` putting `δ` in Noether position, the pushforward `npPush δ T F` of its
coefficients on `{δ = 0}` is again of this kind on `ℂ^{m-1}`. -/
def ConsLoc (p : ℕ) : (m : ℕ) → OSh (TopCat.of (Fin m → ℂ)) → Prop
  | 0, F => ∃ δ : MvPolynomial (Fin 0) ℂ, δ ≠ 0 ∧ FrameLocSys p δ F
  | m' + 1, F => ∃ δ : MvPolynomial (Fin (m' + 1)) ℂ, δ ≠ 0 ∧ FrameLocSys p δ F ∧
      ∃ T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ,
        IsUnit (finSuccEquiv ℂ m' (T δ)).leadingCoeff ∧ ConsLoc p m' (npPush δ T F)

/-- `IHk` is monotone in the dimension. -/
lemma IHk.mono {p : ℕ} [Fact p.Prime] {d d' : ℕ} (h : IHk p d) (hd : d' ≤ d) : IHk p d' :=
  fun e he => h e (lt_of_lt_of_le he hd)

/-- On `ℂ⁰`, `QuotKillE` holds vacuously for `δ ≠ 0`: `R' ⧸ (δ)` is the zero ring. -/
theorem quotKillE_zero (δ : MvPolynomial (Fin 0) ℂ) (hδ : δ ≠ 0) (G : OSh (TopCat.of (zSet δ))) (n : ℕ) :
    QuotKillE δ G n := by
  have hu : IsUnit δ := by
    rw [eq_C_of_isEmpty δ]
    refine (isUnit_iff_ne_zero.2 fun h0 => hδ ?_).map C
    rw [eq_C_of_isEmpty δ, h0, map_zero]
  intro R' _ _ _ y 𝔮 h𝔮
  exfalso
  have h1 : (1 : R' ⧸ Ideal.span {algebraMap (MvPolynomial (Fin 0) ℂ) R' δ}) = 0 := by
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_eq_top.2 (hu.map _)]
    exact Submodule.mem_top
  exact h𝔮.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ 𝔮.zero_mem))

/-- **Étale-local killing for recursively stratified local systems, in every positive degree.** -/
theorem etKill_of_consLoc (p : ℕ) [Fact p.Prime] :
    ∀ (m : ℕ) (F : OSh (TopCat.of (Fin m → ℂ))), IHk p (m + 1) → ConsLoc p m F → ∀ n : ℕ, EtKill F (n + 1)
  | 0, F, hIH, ⟨δ, hδ, hF⟩, n =>
    frameLocSys_etKill_of_quotKillE δ p hIH hδ F hF n (quotKillE_zero δ hδ _ _)
  | m' + 1, F, hIH, ⟨δ, hδ, hF, T, hT, hC⟩, n =>
    frameLocSys_etKill_of_quotKillE δ p hIH hδ F hF n
      (quotKillE_of_coordChange_push δ T hT _
        (etKill_of_consLoc p m' (npPush δ T F) (IHk.mono hIH (by omega)) hC n))

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
