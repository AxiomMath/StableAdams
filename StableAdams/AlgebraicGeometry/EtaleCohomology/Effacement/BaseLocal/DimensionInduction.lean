/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.EtaleBaseChange
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.FiniteDirectImagePullback
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.LocalToGlobal
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.InductionBase
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.StratifiedLocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.CurveFamily
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.GoodLocusPoint
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BoundedDimension
import StableAdams.RingTheory.KrullDimension.Integral
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.CoverVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.SingularComponent
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.FiniteClosedStratum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher killing on finite curve families, and the induction step for `IHk`

Let `G' : ℂ[x₀, …, x_m] → A` be a finite curve family with covering data, and `R` an étale `P = ℂ[x₁, …, x_m]`-algebra.

* `etSpec`, `etV`, `etA`, `etW`: the base change `V = Spec R ×_{Spec P} Spec A` with its maps to `Spec A` and
  `Spec R`. `etale_etA`: `V ⟶ Spec A` is étale. `range_etA`: its range is the preimage of the range of
  `Spec R ⟶ Spec P`.
* **`et_square`**: the analytic square `Pt(V) ⟶ Pt(A) ⟶ ℂ^m` equals `Pt(V) ⟶ Pt(R) ⟶ ℂ^m`.
* **`curve_point_eff`**: under `IHk p (m + 1)`, every `c ∈ H^{q+2}(Pt(Spec A); 𝔽_p)` and every point `z` of
  `Spec A` admit an étale `u : V ⟶ Spec A` with `z ∈ range u` and `u^* c = 0`. This uses `curve_total_kill` at the prime under `z`.
* **`higherKill_of_curveFam`**: hence `HigherKill p (Spec A)` (Algebra `killable_of_local`).
* **`ihk_succ`**: `IHk p (m + 1) → IHk p (m + 2)`. A reduced `B` finite over `ℂ[x₀, …, x_m]` carries a finite
  curve family with covering data (cp-StratumCurveData `exists_curveFam_stratum` with `J = ⊤`).

No dominance, Serre or local-system hypothesis is added, and all points of `Spec A` are covered.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry MvPolynomial
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section square

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (R : Type) [CommRing R] [Algebra ℂ R] [Algebra (MvPolynomial (Fin m) ℂ) R]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R]

/-- `Spec R ⟶ Spec P`. -/
abbrev etSpec : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (MvPolynomial (Fin m) ℂ)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) ℂ) R))

lemma specStr_et : specStr R = etSpec (m := m) R ≫ specStr (MvPolynomial (Fin m) ℂ) := by
  simp only [specStr, etSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rw [← IsScalarTower.algebraMap_eq]

/-- **The base change** `V = Spec R ×_{Spec P} Spec A`, over `ℂ` through `Spec A`. -/
def etV : Over SpecC := Over.mk (pullback.snd (etSpec R) (baseSpec G') ≫ specStr A)

/-- `V ⟶ Spec A`. -/
def etA : etV G' R ⟶ Over.mk (specStr A) := Over.homMk (pullback.snd _ _) rfl

/-- `V ⟶ Spec R`. -/
def etW : etV G' R ⟶ Over.mk (specStr R) := Over.homMk (pullback.fst _ _) (by
  change pullback.fst _ _ ≫ specStr R = pullback.snd _ _ ≫ specStr A
  rw [specStr_et (m := m) R, specStr_base G']
  have := pullback.condition_assoc (f := etSpec R) (g := baseSpec G') (specStr (MvPolynomial (Fin m) ℂ))
  simpa only [Category.assoc] using this)

omit [Algebra ℂ R] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R] in
/-- **`V ⟶ Spec A` is étale** when `R` is étale over `P`. -/
theorem etale_etA [Algebra.Etale (MvPolynomial (Fin m) ℂ) R] : Etale (etA G' R).left := by
  change Etale (pullback.snd (etSpec (m := m) R) (baseSpec G'))
  have : Etale (etSpec (m := m) R) := by
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin m) ℂ) R)))
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.2 inferInstance
  infer_instance

omit [Algebra ℂ R] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R] in
theorem range_etA : Set.range (etA G' R).left = (baseSpec G') ⁻¹' Set.range (etSpec R) := by
  change Set.range (pullback.snd (etSpec R) (baseSpec G')) = _
  rw [Scheme.Pullback.range_snd]

/-- **The analytic square of the base change.** -/
theorem et_square :
    (ptFunctor.map (etA G' R) ≫ (ptSpecIso (A := A)).hom) ≫ curveSigma G' =
      (ptFunctor.map (etW G' R) ≫ (ptSpecIso (A := R)).hom) ≫ etPt (m := m) (R' := R) := by
  ext v i
  set x := v.1 with hx
  set χA := (affPtEquiv A).symm (Pt.map (etV G' R).hom (etA G' R).left (Over.w _) v) with hχA
  set χR := (affPtEquiv R).symm (Pt.map (etV G' R).hom (etW G' R).left (Over.w _) v) with hχR
  have hL : (((ptFunctor.map (etA G' R) ≫ (ptSpecIso (A := A)).hom) ≫ curveSigma G') v) i =
      AffPt.comap (G'.comp (rename Fin.succ)) χA (X i) := by
    change ((affPtHomeomorph A).symm (Pt.map (etV G' R).hom (etA G' R).left (Over.w _) v))
      (G' (X i.succ)) = _
    rw [affPtHomeomorph_symm_eq]
    change χA (G' (X i.succ)) = χA (G' (rename Fin.succ (X i)))
    rw [rename_X]
  have hR : (((ptFunctor.map (etW G' R) ≫ (ptSpecIso (A := R)).hom) ≫ etPt (m := m) (R' := R)) v) i =
      AffPt.comap (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R) χR (X i) := by
    change ((affPtHomeomorph R).symm (Pt.map (etV G' R).hom (etW G' R).left (Over.w _) v))
      (algebraMap (MvPolynomial (Fin m) ℂ) R (X i)) = _
    rw [affPtHomeomorph_symm_eq]
    rfl
  rw [hL, hR]
  congr 1
  apply (affPtEquiv (MvPolynomial (Fin m) ℂ)).injective
  rw [affPtEquiv_comap, affPtEquiv_comap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Subtype.ext
  change (x ≫ pullback.snd _ _) ≫ baseSpec G' = (x ≫ pullback.fst _ _) ≫ etSpec R
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => x ≫ z) pullback.condition.symm).trans
    (Category.assoc _ _ _).symm)

end square

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
/-- **Actual singular classes of a finite curve family die étale-locally at every point**, under `IHk p (m + 1)`. -/
theorem curve_point_eff {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) [Algebra.FiniteType ℂ A]
    (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (q : ℕ) (c : ConstCoh.H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj (Over.mk (specStr A)))) (q + 1 + 1))
    (z : Spec (CommRingCat.of A)) :
    ∃ (V : Over SpecC) (u : V ⟶ Over.mk (specStr A)), Etale u.left ∧ z ∈ Set.range u.left ∧
      ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map u)) (q + 1 + 1) c = 0 := by
  let cA := ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptSpecIso (A := A)).inv) (q + 1 + 1) c
  let a := ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (topIncl (TopCat.of (AffPt A)))) (q + 1 + 1) cA
  let ξ := (affPtConstExtEquivSucc (ZMod p) (⊤ : Opens (TopCat.of (AffPt A))) (q + 1)).symm a
  have := (baseSpec G' z).isPrime
  obtain ⟨R, iR, iA, iE, Q, hQ, hQc, hk⟩ := curve_total_kill hIH G' hG' hH hcov q ξ (baseSpec G' z).asIdeal
  let _ : Algebra ℂ R :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R).comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let V := etV G' R
  let v := etA G' R
  have hv : Etale v.left := etale_etA G' R
  have hz : z ∈ Set.range v.left := by
    rw [range_etA]
    refine ⟨⟨Q, hQ⟩, ?_⟩
    apply PrimeSpectrum.ext
    exact hQc
  have hkV : pullTop (ptFunctor.map v ≫ (ptSpecIso (A := A)).hom) ξ = 0 :=
    hk _ (ptFunctor.map (etW G' R) ≫ (ptSpecIso (A := R)).hom) (et_square G' R)
  have hkV' : extPull (ptFunctor.map v ≫ (ptSpecIso (A := A)).hom) ⊤ (kX (ZMod p) A) (q + 1 + 1) ξ = 0 :=
    extPull_top_eq_zero_of_pullTop _ hkV
  obtain ⟨x, rfl⟩ := hz
  obtain ⟨R₀, f, hf, y, hy⟩ := Scheme.exists_Spec_apply_eq x
  let V₀ : Over SpecC := Over.mk (f ≫ V.hom)
  let ι' : V₀ ⟶ V := Over.homMk f rfl
  refine ⟨V₀, ι' ≫ v, ?_, ⟨y, ?_⟩, ?_⟩
  · change Etale (f ≫ v.left)
    infer_instance
  · change (f ≫ v.left) y = v.left x
    rw [Scheme.Hom.comp_apply, hy]
  -- the affine chart
  have : IsAffine V₀.left := by change IsAffine (Spec R₀); infer_instance
  have : LocallyOfFiniteType (specStr A) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.finiteType_algebraMap.2 inferInstance)
  have : LocallyOfFiniteType (Over.mk (specStr A)).hom := this
  have : LocallyOfFiniteType V₀.hom := by
    change LocallyOfFiniteType (f ≫ V.hom)
    rw [← Over.w v]
    infer_instance
  have : Algebra.FiniteType ℂ (ZAlg V₀) := affCoef_finiteType V₀
  let ψ₀ := ptFunctor.map (ι' ≫ v) ≫ (ptSpecIso (A := A)).hom
  have e : ψ₀ = ptFunctor.map ι' ≫ (ptFunctor.map v ≫ (ptSpecIso (A := A)).hom) := by
    simp only [ψ₀, Functor.map_comp, Category.assoc]
  have hfull : extPull ψ₀ ⊤ (kX (ZMod p) A) (q + 1 + 1) ξ = 0 := by
    refine extPull_eq_zero_congr e.symm _ _ _ _ ?_
    refine (extPull_comp_eq_zero_iff (ptFunctor.map ι') (ptFunctor.map v ≫ (ptSpecIso (A := A)).hom) _ _ _ ξ).1 ?_
    rw [hkV', map_zero]
  let g := (ptAffTopIso V₀).inv ≫ ψ₀
  have hg : extPull g ⊤ (kX (ZMod p) A) (q + 1 + 1) ξ = 0 :=
    (extPull_comp_eq_zero_iff (ptAffTopIso V₀).inv ψ₀ ⊤ _ _ ξ).1 (by rw [hfull, map_zero])
  have hct : cTransfer (ZMod p) g ⊤ (q + 1 + 1) ξ = 0 := by
    rw [cTransfer_eq_extPull]
    change (extPull g ⊤ (kX (ZMod p) A) (q + 1 + 1) ξ).comp _ _ = 0
    rw [hg]
    apply CategoryTheory.Abelian.Ext.zero_comp
  have hsing := affPtConstExtEquivSucc_pull (ZMod p) g ⊤ (q + 1) ξ
  rw [hct, map_zero, AddEquiv.apply_symm_apply] at hsing
  have h2 : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map g) (q + 1 + 1) cA = 0 := by
    have hsing' : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (restrMap g ⊤)) (q + 1 + 1) a = 0 := hsing.symm
    have h3 : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (restrMap g ⊤ ≫ topIncl (TopCat.of (AffPt A)))) (q + 1 + 1)
        cA = 0 := (hmap_map_comp (ZMod p) (restrMap g ⊤) (topIncl (TopCat.of (AffPt A))) (q + 1 + 1) cA).trans hsing'
    have h3' : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (topIncl (TopCat.of (AffPt (ZAlg V₀))) ≫ g)) (q + 1 + 1)
        cA = 0 :=
      (congrArg (fun f => ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map f) (q + 1 + 1) cA)
        (restrMap_top_comp_topIncl g)).symm.trans h3
    have h3'' := (hmap_map_comp (ZMod p) (topIncl (TopCat.of (AffPt (ZAlg V₀)))) g (q + 1 + 1) cA).symm.trans h3'
    have h4 := congrArg (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (topRetr (TopCat.of (AffPt (ZAlg V₀)))))
      (q + 1 + 1)) h3''
    have e4 : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (topRetr (TopCat.of (AffPt (ZAlg V₀))))) (q + 1 + 1)
        (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (topIncl (TopCat.of (AffPt (ZAlg V₀))))) (q + 1 + 1)
          (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map g) (q + 1 + 1) cA)) =
        ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map g) (q + 1 + 1) cA := by
      rw [← hmap_map_comp, topRetr_comp_topIncl, hmap_map_id]
    exact e4.symm.trans (h4.trans (map_zero _))
  have hc' : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptSpecIso (A := A)).hom) (q + 1 + 1) cA = c := by
    change ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptSpecIso (A := A)).hom) (q + 1 + 1)
      (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptSpecIso (A := A)).inv) (q + 1 + 1) c) = c
    rw [← hmap_map_comp, Iso.hom_inv_id, hmap_map_id]
  have h5 : ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map g) (q + 1 + 1) cA =
      ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptAffTopIso V₀).inv) (q + 1 + 1)
        (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (ι' ≫ v))) (q + 1 + 1) c) :=
    (hmap_map_comp (ZMod p) (ptAffTopIso V₀).inv (ptFunctor.map (ι' ≫ v) ≫ (ptSpecIso (A := A)).hom)
      (q + 1 + 1) cA).trans (congrArg (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptAffTopIso V₀).inv) (q + 1 + 1))
        ((hmap_map_comp (ZMod p) (ptFunctor.map (ι' ≫ v)) (ptSpecIso (A := A)).hom (q + 1 + 1) cA).trans
          (congrArg (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (ι' ≫ v))) (q + 1 + 1)) hc')))
  exact (ConstCoh.Hmap_bijective_of_isIso (ZMod p) (TopCat.toSSet.map (ptAffTopIso V₀).inv) (q + 1 + 1)).1
    (h5.symm.trans (h2.trans (map_zero _).symm))

/-- **Higher killing on a finite curve family**, under `IHk p (m + 1)`. -/
theorem higherKill_of_curveFam {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) [Algebra.FiniteType ℂ A]
    (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A) (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) :
    HigherKill p (Over.mk (specStr A)) := by
  intro q c
  refine killable_of_local _ c fun z => ?_
  obtain ⟨V, u, hu, hz, h0⟩ := curve_point_eff hIH G' hG' hH hcov q c z
  refine ⟨V, u, hu, hz, ?_⟩
  rw [h0]
  exact killable_zero _ _

/-- A reduced algebra finite over a polynomial ring is of finite type over `ℂ`. -/
lemma finiteType_of_finite_poly {B : Type} [CommRing B] [Algebra ℂ B] {e : ℕ}
    (G : MvPolynomial (Fin e) ℂ →ₐ[ℂ] B) (hG : (G : MvPolynomial (Fin e) ℂ →+* B).Finite) :
    Algebra.FiniteType ℂ B := by
  rw [← RingHom.finiteType_algebraMap, ← G.comp_algebraMap]
  exact hG.finiteType.comp (RingHom.finiteType_algebraMap.2 inferInstance)

/-- **The induction step for higher killing**: `IHk p (m + 1) → IHk p (m + 2)`. -/
theorem ihk_succ {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) : IHk p (m + 1 + 1) := by
  intro e he B _ _ _ G hG
  rcases Nat.lt_succ_iff_lt_or_eq.1 he with h | rfl
  · exact hIH e h B G hG
  · have : Algebra.FiniteType ℂ B := finiteType_of_finite_poly G hG
    obtain ⟨G', H, hG', hH, hcov, -⟩ :=
      exists_curveFam_stratum G hG (⊤ : Ideal B) 1 one_ne_zero Submodule.mem_top
    exact higherKill_of_curveFam hIH G' hG' hH hcov

/-- **The base case `IHk p 2`** (Algebra `higherKill_of_finite_le_one`: finite over at most one variable). -/
theorem ihk_two (p : ℕ) [Fact p.Prime] : IHk p 2 := fun _ he _ _ _ _ G hG =>
  higherKill_of_finite_le_one p (by omega) G hG

/-- **`IHk p d` for every `d`**, by `ihk_two` and the induction step `ihk_succ`. -/
theorem ihk_all (p : ℕ) [Fact p.Prime] : ∀ d, IHk p d
  | 0 => IHk.mono (ihk_two p) (by omega)
  | 1 => IHk.mono (ihk_two p) (by omega)
  | m + 2 => ihk_succ (m := m) (ihk_all p (m + 1))

/-- **Higher killing on every affine scheme of finite type over `ℂ`.** -/
theorem higherKill_affine (p : ℕ) [Fact p.Prime] (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    HigherKill p Z := by
  have : Algebra.FiniteType ℂ (ZAlg Z) := affCoef_finiteType Z
  rcases subsingleton_or_nontrivial (ZAlg Z) with h | h
  · refine higherKill_of_ringKrullDim_le (m := 0) (ihk_all p 1) Z ?_
    rw [ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  · obtain ⟨s, g, -, hg⟩ := exists_finite_inj_algHom_of_fg ℂ (ZAlg Z)
    let _ : Algebra (MvPolynomial (Fin s) ℂ) (ZAlg Z) := (g : MvPolynomial (Fin s) ℂ →+* ZAlg Z).toAlgebra
    have : Module.Finite (MvPolynomial (Fin s) ℂ) (ZAlg Z) := hg
    have : Algebra.IsIntegral (MvPolynomial (Fin s) ℂ) (ZAlg Z) := Algebra.IsIntegral.of_finite _ _
    refine higherKill_of_ringKrullDim_le (m := s) (ihk_all p (s + 1)) Z ?_
    rw [← ringKrullDim_mvPolynomial_fin s]
    exact ringKrullDim_le_of_isIntegral

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
