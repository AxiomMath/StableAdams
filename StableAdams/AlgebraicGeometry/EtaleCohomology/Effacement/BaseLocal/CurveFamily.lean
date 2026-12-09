/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.Topology.Sheaves.DirectImage.StalkwiseVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.FiniteDirectImagePullback
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.StratumClassLift
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Ideal.ConstructibleRecursion
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.HigherVanishing
public import StableAdams.Topology.Sheaves.Leray.TwoRowVanishing
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-étale-local killing of all higher classes of a curve family (BaseKill)

Let `G' : ℂ[x₀, …, x_m] → A` be a finite curve family with covering data `H`, `σ = curveSigma G'`, and assume the
dimension hypothesis `IHk p (m + 1)`.
* `extPull_top_eq`, `pullTop_eq_zero_of_extPull_top`: on the top open, `extPull` and `pullTop` differ by the
  canonical isomorphism of free sheaves;
* `extLocVanish_of_iso`;
* **`curve_extLocVanish_kX`**: `R^{q+2} σ_* 𝔽_p = 0` for the constant coefficient (`curveFam_extLocVanish_jShriek` with the empty stratum
  and `kernelTopIso`);
* **`curve_total_kill`**: every class `c ∈ H^{n+2}(AffPt A; 𝔽_p)` dies base-étale-locally. For every prime `𝔭` of
  `ℂ[x₁, …, x_m]` there is an étale `ℂ[x₁, …, x_m] → R''` with a prime over `𝔭` such that `c` pulls back to zero
  along every `ψ : X'' ⟶ AffPt A` lying over `AffPt R''` (`ψ ≫ σ = σ'' ≫ etPt`).

Proof: the two-row Leray (`leray_two_step`). The `R¹`-component dies by `etKill_rOne` at the base
(`etKill_base`). The remaining `σ_*`-class on the étale neighbourhood dies by `etKill_sigma` there. The two
étale steps compose.

This is BaseKill(m), for all degrees `≥ 2`, at every base point including the bad locus. All
components are kept, and no Serre, dominance or local-system hypothesis is added.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
 StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section top

variable {X Y : TopCat.{0}} (g : X ⟶ Y) {F : OSh Y} {n : ℕ}

/-- The canonical isomorphism `ℤ_{g⁻¹ ⊤} ≅ ℤ_X` relating the two pullbacks. -/
def freeTopCmp : freeOpen ((Opens.map g).obj (⊤ : Opens Y)) ≅ topFree X :=
  (freePullOpenIso g ⊤).symm ≪≫ freePullIso g

/-- Composing two degree-zero factors, over an arbitrary abelian category and with every term named by an equation. -/
private lemma mk₀_comp_eq_aux {C : Type 1} [Category.{0} C] [Abelian C] [HasExt.{0} C] {A B B' D : C} {n : ℕ}
    {ab : A ⟶ B} {c : B ⟶ B'} {a : A ⟶ B'} (h : ab ≫ c = a) {z : Ext.{0} B D n} {w : Ext.{0} B' D n}
    (hz : z = (Ext.mk₀ c).comp w (zero_add n)) {l : Ext.{0} A D n} (hl : l = (Ext.mk₀ ab).comp z (zero_add n)) :
    l = (Ext.mk₀ a).comp w (zero_add n) := by
  rw [hl, hz, ← h, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]

/-- **On the top open, `extPull` is `pullTop` up to the canonical isomorphism.** -/
lemma extPull_top_eq (x : Ext.{0} (topFree Y) F n) :
    extPull g ⊤ F n x = (Ext.mk₀ (freeTopCmp g).hom).comp (pullTop g x) (zero_add n) := by
  exact mk₀_comp_eq_aux rfl (mapExactFunctor_eq_of_pullTop g x) (extPull_apply g ⊤ F n x)

lemma extPull_top_eq_zero_of_pullTop {x : Ext.{0} (topFree Y) F n} (h : pullTop g x = 0) :
    extPull g ⊤ F n x = 0 := by
  rw [extPull_top_eq, h, Ext.comp_zero]

lemma pullTop_eq_zero_of_extPull_top {x : Ext.{0} (topFree Y) F n} (h : extPull g ⊤ F n x = 0) :
    pullTop g x = 0 := by
  have e : pullTop g x = (Ext.mk₀ (freeTopCmp g).inv).comp (extPull g ⊤ F n x) (zero_add n) := by
    rw [extPull_top_eq, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [e, h, Ext.comp_zero]

end top

/-- `ExtLocVanish` is invariant under isomorphisms of coefficients. -/
lemma extLocVanish_of_iso {X Y : TopCat.{0}} (f : X ⟶ Y) {F F' : OSh X} (e : F ≅ F') {n : ℕ}
    (h : ExtLocVanish f F n) : ExtLocVanish f F' n := by
  intro V y hy c
  obtain ⟨W, hWV, hyW, hW⟩ := h V y hy (c.comp (Ext.mk₀ e.inv) (add_zero _))
  refine ⟨W, hWV, hyW, ?_⟩
  have h1 : extRes ((Opens.map f).monotone hWV) c =
      (extRes ((Opens.map f).monotone hWV) (c.comp (Ext.mk₀ e.inv) (add_zero _))).comp (Ext.mk₀ e.hom)
        (add_zero _) := by
    change (Ext.mk₀ _).comp c _ = ((Ext.mk₀ _).comp (c.comp (Ext.mk₀ e.inv) _) _).comp (Ext.mk₀ e.hom) _
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id,
      Ext.comp_mk₀_id]
  rw [h1, hW, Ext.zero_comp]

/-- Elimination rule for an étale neighbourhood existential, with the final clause kept abstract. -/
private lemma exists_etale_elim {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R' : Type) [CommRing R'] [Algebra R R'], Prop} {C : Prop}
    (h : ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ P R')
    (k : ∀ (R' : Type) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime],
      Q.comap (algebraMap R R') = 𝔮 → P R' → C) : C := by
  obtain ⟨R', _, _, _, Q, _, hQc, hP⟩ := h
  exact k R' Q hQc hP

/-- Introduction rule for an étale neighbourhood existential, with the final clause kept abstract. -/
private lemma exists_etale_intro {R : Type} [CommRing R] {𝔮 : Ideal R}
    {P : ∀ (R' : Type) [CommRing R'] [Algebra R R'], Prop} (R' : Type) [CommRing R'] [Algebra R R']
    [Algebra.Etale R R'] (Q : Ideal R') [Q.IsPrime] (hQ : Q.comap (algebraMap R R') = 𝔮) (h : P R') :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔮 ∧ P R' :=
  ⟨R', _, _, ‹_›, Q, ‹_›, hQ, h⟩

/-- The two-row Leray chase of `curve_total_kill`, for arbitrary spaces: the `R¹`-component `y` of `c`, and for every
`φ` killing `y` a class `β` whose vanishing along `φ₂` kills `c` along every `ψ` over `φ₂ ≫ φ`. -/
private lemma total_kill_aux {X Y : TopCat.{0}} (σ : X ⟶ Y) (F : OSh X)
    (hR : ∀ q, ExtLocVanish σ F (q + 1)) (n : ℕ) (c : Ext.{0} (topFree X) F (n + 2)) :
    ∃ y : Ext.{0} (topFree Y) (AbelianSheafLerayShift.genR σ F) (n + 1), ∀ {Y' : TopCat.{0}} (φ : Y' ⟶ Y), pullTop φ y = 0 →
      ∃ β : Ext.{0} (topFree Y') ((oPull φ).obj ((oPush σ).obj F)) (n + 1 + 1),
        ∀ {X'' Y'' : TopCat.{0}} (φ₂ : Y'' ⟶ Y') (ψ : X'' ⟶ X) (σ'' : X'' ⟶ Y''),
          ψ ≫ σ = σ'' ≫ (φ₂ ≫ φ) → pullTop φ₂ β = 0 → pullTop ψ c = 0 := by
  refine ⟨((AbelianSheafLerayShift.genShiftEquiv σ F hR ⊤ n).symm c).comp (Ext.mk₀ (AbelianSheafLerayShift.genZR σ F)) (add_zero _),
    fun {Y'} φ hk1 => ?_⟩
  obtain ⟨β, hβ⟩ := leray_two_step σ F hR φ ⊤ n c (extPull_top_eq_zero_of_pullTop _ hk1)
  exact ⟨β, fun φ₂ ψ σ'' hsq h => pullTop_eq_zero_of_extPull_top ψ
    (hβ φ₂ ψ σ'' hsq (extPull_top_eq_zero_of_pullTop φ₂ h))⟩

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] {m : ℕ}

/-- **`R^{q+2} σ_* 𝔽_p = 0` for a finite curve family with covering data.** -/
theorem curve_extLocVanish_kX (k : Type) [Field k] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (q : ℕ) :
    ExtLocVanish (curveSigma G') (kX k A) (q + 1) := by
  have hZ : ((((Ideal.Quotient.mkₐ ℂ (⊤ : Ideal A)).comp (G'.comp (rename Fin.succ))) :
      MvPolynomial (Fin m) ℂ →ₐ[ℂ] A ⧸ (⊤ : Ideal A)) : MvPolynomial (Fin m) ℂ →+* A ⧸ (⊤ : Ideal A)).Finite :=
    RingHom.Finite.of_surjective _ fun b => ⟨0, Subsingleton.elim _ _⟩
  exact extLocVanish_of_iso _ (kernelTopIso (A := A) (AddCommGrpCat.of k))
    (curveFam_extLocVanish_jShriek k G' hG' hH hcov ⊤ hZ q)

/-- **BaseKill: every higher class of a finite curve family dies base-étale-locally**, at every base prime, under
`IHk p (m + 1)`. -/
theorem curve_total_kill {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1))
    (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (n : ℕ)
    (c : Ext.{0} (topFree (TopCat.of (AffPt A))) (kX (ZMod p) A) (n + 2))
    (𝔭 : Ideal (MvPolynomial (Fin m) ℂ)) [𝔭.IsPrime] :
    ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra (MvPolynomial (Fin m) ℂ) R'')
      (_ : Algebra.Etale (MvPolynomial (Fin m) ℂ) R'') (Q : Ideal R'') (_ : Q.IsPrime),
      Q.comap (algebraMap (MvPolynomial (Fin m) ℂ) R'') = 𝔭 ∧
      (letI : Algebra ℂ R'' :=
        ((algebraMap (MvPolynomial (Fin m) ℂ) R'').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
      haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
      ∀ {X'' : TopCat.{0}} (ψ : X'' ⟶ TopCat.of (AffPt A)) (σ'' : X'' ⟶ TopCat.of (AffPt R'')),
        ψ ≫ curveSigma G' = σ'' ≫ etPt (m := m) (R' := R'') → pullTop ψ c = 0) := by
  have hR : ∀ q, ExtLocVanish (curveSigma G') (kX (ZMod p) A) (q + 1) :=
    curve_extLocVanish_kX (ZMod p) G' hG' hH hcov
  obtain ⟨y, hy⟩ := total_kill_aux (curveSigma G') (kX (ZMod p) A) hR n c
  -- the `R¹`-component and its base kill
  refine exists_etale_elim (etKill_base (F := AbelianSheafLerayShift.genR (curveSigma G') (kX (ZMod p) A))
    (etKill_rOne p G' hG' hH hcov hIH n) y 𝔭) ?_
  intro R₁ i1 i2 i3 Q₁ hQ₁ hQ₁c hk1
  obtain ⟨β, hβ⟩ := hy _ hk1
  -- the remaining `σ_*`-class on the étale neighbourhood
  refine exists_etale_elim (etKill_sigma p G' hG' hH hcov hIH (n + 1) R₁ β Q₁) ?_
  intro R₂ j1 j2 j3 Q₂ hQ₂ hQ₂c hk2
  let _ : Algebra ℂ R₁ :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R₁).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra ℂ R₂ := ((algebraMap R₁ R₂).comp (algebraMap ℂ R₁)).toAlgebra
  have : IsScalarTower ℂ R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := towerAlg (m := m) (R' := R₁) (R'' := R₂)
  have : IsScalarTower (MvPolynomial (Fin m) ℂ) R₁ R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale (MvPolynomial (Fin m) ℂ) R₂ := Algebra.Etale.comp (MvPolynomial (Fin m) ℂ) R₁ R₂
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpt := etPt_tower (m := m) (R' := R₁) (R'' := R₂)
  refine exists_etale_intro R₂ Q₂ ?_ ?_
  · change Q₂.comap ((algebraMap R₁ R₂).comp (algebraMap (MvPolynomial (Fin m) ℂ) R₁)) = 𝔭
    rw [← Ideal.comap_comap, hQ₂c, hQ₁c]
  · intro X'' ψ σ'' hsq
    refine hβ _ ψ σ'' ?_ hk2
    exact hsq.trans (congrArg (σ'' ≫ ·) hpt)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
