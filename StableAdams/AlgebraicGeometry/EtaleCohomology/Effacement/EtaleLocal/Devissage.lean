/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
public import StableAdams.Topology.Sheaves.Cohomology.PullbackComp
public import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Devissage
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The dévissage of `EtKill`

* `etKill_comp`: `EtKill F n` kills classes with coefficients `(R' → R'')^* etPt^* F` on any étale step.
* **`etKill_devissage`**: let `0 ⟶ S.X₁ ⟶ S.X₂ ⟶ S.X₃ ⟶ 0` be short exact on `ℂ^m` and `f : A ⟶ S.X₁` a
  monomorphism. If `EtKill S.X₂ (n + 1)`, `EtKill S.X₃ n` and `EtKill (coker f) n`, then `EtKill A (n + 1)`. This is
  `kill_devissage` on every étale neighbourhood, with the three étale towers composed.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ}

/-- **`EtKill` kills classes pulled back along a further étale step.** -/
theorem etKill_comp {F : OSh (TopCat.of (Fin m → ℂ))} {n : ℕ} (h : EtKill F n) (R' : Type) [CommRing R']
    [Algebra (MvPolynomial (Fin m) ℂ) R'] [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] (R'' : Type) [CommRing R'']
    [Algebra R' R''] [Algebra.Etale R' R''] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
    haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (b : Ext.{0} (topFree (TopCat.of (AffPt R'')))
        ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R'') ≫ etPt (m := m) (R' := R'))).obj F) n)
      (𝔮 : Ideal R'') [𝔮.IsPrime],
      ∃ (R''' : Type) (_ : CommRing R''') (_ : Algebra R'' R''') (_ : Algebra.Etale R'' R''') (Q : Ideal R''')
        (_ : Q.IsPrime), Q.comap (algebraMap R'' R''') = 𝔮 ∧
        (letI : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
        haveI : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R'' R''')) b = 0) := by
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
  have : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro b 𝔮 _
  let _ := towerAlg (m := m) (R' := R') (R'' := R'')
  have : IsScalarTower (MvPolynomial (Fin m) ℂ) R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale (MvPolynomial (Fin m) ℂ) R'' := Algebra.Etale.comp (MvPolynomial (Fin m) ℂ) R' R''
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hpt := etPt_tower (m := m) (R' := R') (R'' := R'')
  let ι : (oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R'') ≫ etPt (m := m) (R' := R'))).obj F ≅
      (oPull (etPt (m := m) (R' := R''))).obj F := eqToIso (by rw [hpt])
  obtain ⟨R''', i1, i2, i3, Q, hQ, hQc, hk⟩ := h R'' (b.comp (Ext.mk₀ ι.hom) (add_zero n)) 𝔮
  refine ⟨R''', i1, i2, i3, Q, hQ, hQc, ?_⟩
  let _ : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
  have : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [pullTop_comp_mk₀] at hk
  exact eq_zero_of_comp_mk₀_iso' ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R'' R'''))).mapIso ι) _ hk


set_option maxHeartbeats 4000000 in
/-- **The dévissage of `EtKill`.** -/
theorem etKill_devissage {S : ShortComplex (OSh (TopCat.of (Fin m → ℂ)))} (hS : S.ShortExact)
    {A : OSh (TopCat.of (Fin m → ℂ))} (f : A ⟶ S.X₁) [Mono f] {n : ℕ} (h2 : EtKill S.X₂ (n + 1))
    (h3 : EtKill S.X₃ n) (hQ : EtKill (cokernel f) n) : EtKill A (n + 1) := by
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z 𝔮 _
  have : (oPull (etPt (m := m) (R' := R'))).Additive := FiniteAnalytic.additive_oPull _
  have : PreservesFiniteLimits (oPull (etPt (m := m) (R' := R'))) := FiniteAnalytic.preservesFiniteLimits_oPull _
  have : PreservesFiniteColimits (oPull (etPt (m := m) (R' := R'))) :=
    FiniteAnalytic.preservesFiniteColimits_oPull _
  have : (oPull (etPt (m := m) (R' := R'))).PreservesMonomorphisms := FiniteAnalytic.preservesMonomorphisms_oPull _
  have hSP : (S.map (oPull (etPt (m := m) (R' := R')))).ShortExact := hS.map_of_exact _
  have : Mono ((oPull (etPt (m := m) (R' := R'))).map f) := Functor.map_mono _ f
  -- stage 1
  obtain ⟨R'', i1, i2, i3, Q, hQp, hQc, hk1⟩ := h2 R'
    (z.comp (Ext.mk₀ ((oPull (etPt (m := m) (R' := R'))).map f ≫ (S.map (oPull (etPt (m := m) (R' := R')))).f))
      (add_zero _)) 𝔮
  let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
  have : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨b₁, hb₁⟩ := kill_devissage hSP ((oPull (etPt (m := m) (R' := R'))).map f) z
    (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) hk1
  -- stage 2
  let ι₁ := ((pullCompIso (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) (etPt (m := m) (R' := R'))).app S.X₃).symm
  obtain ⟨R''', j1, j2, j3, Q', hQ'p, hQ'c, hk2⟩ := etKill_comp h3 R' R'' (b₁.comp (Ext.mk₀ ι₁.hom) (add_zero n)) Q
  let _ : Algebra ℂ R''' := ((algebraMap R'' R''').comp (algebraMap ℂ R'')).toAlgebra
  have : IsScalarTower ℂ R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hb1z : pullTop (ptHom (IsScalarTower.toAlgHom ℂ R'' R''')) b₁ = 0 := by
    rw [pullTop_comp_mk₀] at hk2
    exact eq_zero_of_comp_mk₀_iso' ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R'' R'''))).mapIso ι₁) _ hk2
  obtain ⟨b₂, hb₂⟩ := hb₁ (ptHom (IsScalarTower.toAlgHom ℂ R'' R''')) hb1z
  -- R''' over R'
  let _ : Algebra R' R''' := ((algebraMap R'' R''').comp (algebraMap R' R'')).toAlgebra
  have : IsScalarTower R' R'' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R''' := Algebra.Etale.comp R' R'' R'''
  have : IsScalarTower ℂ R' R''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hc3 : ptHom (IsScalarTower.toAlgHom ℂ R' R''') =
      ptHom (IsScalarTower.toAlgHom ℂ R'' R''') ≫ ptHom (IsScalarTower.toAlgHom ℂ R' R'') := by
    ext χ r
    rfl
  let κ : (oPull (ptHom (IsScalarTower.toAlgHom ℂ R'' R''') ≫ ptHom (IsScalarTower.toAlgHom ℂ R' R''))).obj
        (cokernel ((oPull (etPt (m := m) (R' := R'))).map f)) ≅
      (oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R''') ≫ etPt (m := m) (R' := R'))).obj (cokernel f) :=
    (oPull _).mapIso (PreservesCokernel.iso (oPull (etPt (m := m) (R' := R'))) f).symm ≪≫
      ((pullCompIso _ (etPt (m := m) (R' := R'))).app (cokernel f)).symm ≪≫ eqToIso (by rw [hc3])
  -- stage 3
  obtain ⟨R'''', k1, k2, k3, Q'', hQ''p, hQ''c, hk3⟩ :=
    etKill_comp hQ R' R''' (b₂.comp (Ext.mk₀ κ.hom) (add_zero n)) Q'
  let _ : Algebra ℂ R'''' := ((algebraMap R''' R'''').comp (algebraMap ℂ R''')).toAlgebra
  have : IsScalarTower ℂ R''' R'''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hb2z : pullTop (ptHom (IsScalarTower.toAlgHom ℂ R''' R'''')) b₂ = 0 := by
    rw [pullTop_comp_mk₀] at hk3
    exact eq_zero_of_comp_mk₀_iso' ((oPull (ptHom (IsScalarTower.toAlgHom ℂ R''' R''''))).mapIso κ) _ hk3
  have hz := hb₂ (ptHom (IsScalarTower.toAlgHom ℂ R''' R'''')) hb2z
  -- R'''' over R'
  let _ : Algebra R' R'''' := ((algebraMap R''' R'''').comp (algebraMap R' R''')).toAlgebra
  have : IsScalarTower R' R''' R'''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R'''' := Algebra.Etale.comp R' R''' R''''
  refine ⟨R'''', inferInstance, inferInstance, inferInstance, Q'', hQ''p, ?_, ?_⟩
  · change Q''.comap ((algebraMap R''' R'''').comp ((algebraMap R'' R''').comp (algebraMap R' R''))) = 𝔮
    rw [← Ideal.comap_comap, ← Ideal.comap_comap, hQ''c, hQ'c, hQc]
  · have : IsScalarTower ℂ R' R'''' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hc4 : ptHom (IsScalarTower.toAlgHom ℂ R' R'''') = ptHom (IsScalarTower.toAlgHom ℂ R''' R'''') ≫
        ptHom (IsScalarTower.toAlgHom ℂ R'' R''') ≫ ptHom (IsScalarTower.toAlgHom ℂ R' R'') := by
      ext χ r
      rfl
    change pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'''')) z = 0
    rw [hc4]
    exact hz

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
