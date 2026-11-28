/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.ProperFiniteFibers
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
public import StableAdams.Topology.Sheaves.ConstantSheaf.ClosedRestriction
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ComplexPoints
import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsRestriction
import StableAdams.Topology.Sheaves.DirectImage.ClosedEmbedding
import StableAdams.Topology.Sheaves.DirectImage.CompStalk
import StableAdams.Topology.Sheaves.Leray.ShiftCurveFamily
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher direct images of `j_! k` along a curve family

Let `σ : AffPt A ⟶ Y` be continuous, and `i` the inclusion of the points of `A ⧸ J` (the closed stratum).
The singular `R^{q+1} σ_* k = 0` (`LocVanish`) is the sheaf-level `ExtLocVanish σ k` for the constant sheaf
(**`extLocVanish_kX_iff`**), by naturality of `affPtConstExtEquivSucc` under restriction.

For the `j_!` term `j_! k = ker(k ⟶ i_* k)` of the restriction sequence:

* **`extLocVanish_jShriek`**: suppose `R^{≥2} σ_* k = 0` and `R^{≥1} (σ ∘ i)_* k = 0` (for example `σ` finite on the
  stratum). Then `R^{≥2} σ_* (j_! k) = 0`. This is the two-out-of-three dévissage and closed composition law
  on the actual sequence `0 ⟶ j_! k ⟶ k ⟶ i_* k ⟶ 0`.
* `extLocVanish_sub_of_shortExact`: the two-out-of-three step used.

* **`curveFam_extLocVanish_jShriek`**: the hypotheses hold for the curve family
  `σ = curveSigma G` (a finite `G`, covering off `{H = 0}`, `H` in Noether position: `curveFam_stalk_zero`)
  whenever the stratum is finite over the base, i.e. `ℂ[x₁, …, x_m] → A ⧸ J` is finite (`finite_locVanish`). Then
  `R^{≥2} σ_* (j_! k) = 0` unconditionally.

`extLocVanish_jShriek` is the hypothesis `∀ n, ExtLocVanish σ F (n + 1)` of the general two-row Leray sequence
for `F = j_! k`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.FiniteAnalytic

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {Y : TopCat.{0}}
  (σ : TopCat.of (AffPt A) ⟶ Y)

/-- **Singular and sheaf-level stalkwise vanishing of `R^{n+1} σ_* k` agree.** -/
theorem extLocVanish_kX_iff (n : ℕ) : ExtLocVanish σ (kX k A) n ↔ LocVanish σ k n := by
  constructor
  · intro h V y hy c
    obtain ⟨W, hWV, hyW, hc⟩ := h V y hy ((affPtConstExtEquivSucc k ((Opens.map σ).obj V) n).symm c)
    refine ⟨W, hWV, hyW, ?_⟩
    have := affPtConstExtEquivSucc_natural k ((Opens.map σ).map (homOfLE hWV)) n
      ((affPtConstExtEquivSucc k ((Opens.map σ).obj V) n).symm c)
    rw [AddEquiv.apply_symm_apply] at this
    rw [← this]
    exact (congrArg (affPtConstExtEquivSucc k ((Opens.map σ).obj W) n) hc).trans (map_zero _)
  · intro h V y hy c
    obtain ⟨W, hWV, hyW, hc⟩ := h V y hy (affPtConstExtEquivSucc k ((Opens.map σ).obj V) n c)
    refine ⟨W, hWV, hyW, (affPtConstExtEquivSucc k ((Opens.map σ).obj W) n).injective ?_⟩
    rw [map_zero]
    exact (affPtConstExtEquivSucc_natural k ((Opens.map σ).map (homOfLE hWV)) n c).trans hc

/-- Two out of three for stalkwise vanishing of higher direct images: `F₃` in degree `n` and `F₂` in degree `n + 1`
give `F₁` in degree `n + 1`. -/
theorem extLocVanish_sub_of_shortExact {X Y : TopCat.{0}} (f : X ⟶ Y) {S : ShortComplex (OSh X)}
    (hS : S.ShortExact) (n : ℕ) (h₃ : ExtLocVanish f S.X₃ n) (h₂ : ExtLocVanish f S.X₂ (n + 1)) :
    ExtLocVanish f S.X₁ (n + 1) := by
  intro V y hy c
  have hres : ∀ {V' U' : Opens X} (h : V' ≤ U') {a b p : ℕ} {P Q : OSh X} (x : Ext.{0} (freeOpen U') P a)
      (β : Ext.{0} P Q b) (hp : a + b = p), extRes h (x.comp β hp) = (extRes h x).comp β hp :=
    by
      intro V' U' h a b p P Q x β hp
      exact (Ext.comp_assoc (Ext.mk₀ (freeOpenMap (homOfLE h))) x β (zero_add _) hp (by omega)).symm
  obtain ⟨W₁, hW₁, hy₁, hc₁⟩ := h₂ V y hy (c.comp (Ext.mk₀ S.f) (add_zero _))
  have hc₁' : (extRes ((Opens.map f).monotone hW₁) c).comp (Ext.mk₀ S.f) (add_zero _) = 0 := by
    rw [← hres, hc₁]
  obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ _ hS _ hc₁' rfl
  obtain ⟨W₂, hW₂, hy₂, hc₂⟩ := h₃ W₁ y hy₁ x₃
  refine ⟨W₂, hW₂.trans hW₁, hy₂, ?_⟩
  rw [← extRes_comp _ ((Opens.map f).monotone hW₂) ((Opens.map f).monotone hW₁), ← hx₃, hres, hc₂, Ext.zero_comp]

/-- **`R^{≥2} σ_* (j_! k) = 0`** when `R^{≥2} σ_* k = 0` and `R^{≥1} (σ ∘ i)_* k = 0`. -/
theorem extLocVanish_jShriek (J : Ideal A)
    (hσ : ∀ q, ExtLocVanish σ (kX k A) (q + 1))
    (hZ : ∀ q, ExtLocVanish (comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ σ) (kX k (A ⧸ J)) q) (q : ℕ) :
    ExtLocVanish σ (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) (q + 1) := by
  have hi : IsFiniteClosed (comapHom (Ideal.Quotient.mkₐ ℂ J)) :=
    isFiniteClosed_comapHom _ (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  have hS := restrSeq_shortExact (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k) hi
    (injective_comapHom_quot J)
  have hemb : Topology.IsClosedEmbedding (comapHom (Ideal.Quotient.mkₐ ℂ J)) :=
    (AffPt.isClosedEmbedding_comap (Ideal.Quotient.mkₐ ℂ J) Ideal.Quotient.mk_surjective).1
  have h₃ : ExtLocVanish σ (restrSeq (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k)).X₃ q :=
    (closed_extLocVanish_comp_iff σ (comapHom (Ideal.Quotient.mkₐ ℂ J)) hemb (kX k (A ⧸ J)) q).1 (hZ q)
  exact extLocVanish_sub_of_shortExact σ hS q h₃ (hσ q)

omit [Algebra.FiniteType ℂ A] in
lemma curveSigma_eq_coordMapHom {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) :
    StableAdams.AlgebraicPermutativeCategories.HigherKilling.curveSigma G = coordMapHom (G.comp (MvPolynomial.rename Fin.succ)) := by
  ext x i
  change x (G (MvPolynomial.X i.succ)) = x (G (MvPolynomial.rename Fin.succ (MvPolynomial.X i)))
  rw [MvPolynomial.rename_X]

omit [Algebra.FiniteType ℂ A] in
lemma comapHom_comp_coordMapHom {d : ℕ} (J : Ideal A) (G : MvPolynomial (Fin d) ℂ →ₐ[ℂ] A) :
    comapHom (Ideal.Quotient.mkₐ ℂ J) ≫ coordMapHom G = coordMapHom ((Ideal.Quotient.mkₐ ℂ J).comp G) := rfl

/-- **`R^{≥2} σ_* (j_! k) = 0` for the curve family**, when the stratum is finite over the base. -/
theorem curveFam_extLocVanish_jShriek {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG : (G : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite) {H : MvPolynomial (Fin (m + 1)) ℂ}
    (hH : IsUnit (MvPolynomial.finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G) {z | MvPolynomial.eval z H ≠ 0}) (J : Ideal A)
    (hZ : (((Ideal.Quotient.mkₐ ℂ J).comp (G.comp (MvPolynomial.rename Fin.succ)) :
      MvPolynomial (Fin m) ℂ →ₐ[ℂ] A ⧸ J) : MvPolynomial (Fin m) ℂ →+* A ⧸ J).Finite) (q : ℕ) :
    ExtLocVanish (StableAdams.AlgebraicPermutativeCategories.HigherKilling.curveSigma G)
      (kernel (restrC (comapHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of k))) (q + 1) := by
  obtain ⟨nq, qq, hq, S, lift, hS, hlift⟩ := StableAdams.AlgebraicPermutativeCategories.HigherKilling.exists_realModel (A := A)
  refine extLocVanish_jShriek k _ J (fun q => ?_) (fun q => ?_) q
  · exact (extLocVanish_kX_iff k _ (q + 1)).2 (locVanish_of_stalk_zero _ k (q + 1)
      (fun v t => StableAdams.AlgebraicPermutativeCategories.HigherKilling.curveFam_stalk_zero k qq hq S hS lift hlift G hG hH hcov v q t))
  · rw [curveSigma_eq_coordMapHom, comapHom_comp_coordMapHom]
    exact (extLocVanish_kX_iff k _ q).2 (finite_locVanish _ k hZ q)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
