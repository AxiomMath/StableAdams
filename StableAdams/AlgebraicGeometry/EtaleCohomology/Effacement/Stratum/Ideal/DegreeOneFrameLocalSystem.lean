/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Ideal.DegreeOneComparison
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.NoetherProjection
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtaleTrivialization
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.LocallyConstant
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeZero.CoveringLocusBasis
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.StalkVectorSpace
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.HypersurfaceGerm
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.FiniteEtaleFrame
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.Killing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.LocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeZero.GermBijective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The degree-one row on every ideal stratum is a `FrameLocSys`

For a finite curve family `G'`, an ideal `I` with stratum `i : V(I) ⟶ ℂ^m` and `ρ = idealRho G' I`, let `D ⊆ V(I)` be
a Serre locus of `ρ` with a basis of contractible opens (`ContrBasisOn D`).
* `idealRFibreClass1_bijective`, **`idealGenClassToR_germ_comp_bijective`**, **`idealROne_rho_germ_bijective`**:
  germ bijectivity of `R¹ ρ_* k` on contractible opens of `D`;
* **`idealROne_pull_germ_bijective_on`**: germ bijectivity of `i^*(R¹ σ_* k)` there;
* `idealFinite_rOne_rho_stalk`, `idealFinite_rOne_pull_stalk`: finite stalks for finite `k`;
* `idealROne_rho_stalk_nsmul_eq_zero`, `idealROne_pull_stalk_nsmul_eq_zero`: `p`-torsion stalks for `k = 𝔽_p`;
* **`idealStratum1_frameLocSys_of_finite`**: along any Noether projection `ν : V(I) → ℂ^d`,
  `ν_*(i^*(R¹ σ_* 𝔽_p))` is a `FrameLocSys` on `{δ₀ ≠ 0}` for some `δ₀ ≠ 0`.

The statements use the original `x₀`, `σ` and all components of `σ⁻¹ V(I)`, with no dominance or
coordinate hypothesis.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- `D` has a basis of contractible opens contained in `D` at each of its points. -/
def ContrBasisOn {X : TopCat.{0}} (D : Set X) : Prop :=
  ∀ y ∈ D, ∀ W' : Opens X, y ∈ W' → ∃ V' : Opens X, y ∈ V' ∧ V' ≤ W' ∧ (V' : Set X) ⊆ D ∧
    ContractibleSpace (V' : Set X)

variable {k : Type} [Field k] {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A} {I : Ideal (MvPolynomial (Fin m) ℂ)} {D : Set (idealW I)}

/-- The degree-one fibre class is bijective on a contractible open of the Serre locus. -/
lemma idealRFibreClass1_bijective
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D)))
    (V : Opens (TopCat.of (idealW I))) (hVD : (V : Set (idealW I)) ⊆ D)
    [ContractibleSpace (V : Set (idealW I))] {z : idealW I} (hz : z ∈ V) :
    Function.Bijective (idealRFibreClass1 k G' I V hz) :=
  (serreOn_fibre_bijective' (idealRho G' I) k (0 + 1) hS (V : Set (idealW I)) hVD hz).comp
    (affPtConstExtEquivSucc k ((Opens.map (idealRho G' I)).obj V) 0).bijective

set_option maxHeartbeats 1600000 in
/-- **The class-level comparison for `R¹ ρ_* k`** on a contractible open of the Serre locus. -/
theorem idealGenClassToR_germ_comp_bijective
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (V : Opens (TopCat.of (idealW I))) (hVD : (V : Set (idealW I)) ⊆ D)
    [ContractibleSpace (V : Set (idealW I))] (y : idealW I) (hy : y ∈ V) :
    Function.Bijective (fun c => TopCat.Presheaf.germ (genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I))).obj V y hy
      (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V c)) := by
  set Rρ := genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I)) with hRρ
  have hb := idealRFibreClass1_bijective (k := k) hS V hVD hy
  refine germ_comp_bijective Rρ.obj V (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V) y hy ?_ ?_
  · rintro c ⟨W, h, hyW, h0⟩
    rw [← genClassToR_natural] at h0
    obtain ⟨W', hW'W, hyW', hc'⟩ :=
      genClassToR_locally_injective (idealRho G' I) (kX k (A ⧸ idealJ G' I)) W _ h0 y hyW
    apply hb.1
    have h00 : idealRFibreClass1 k G' I W' hyW' 0 = 0 := by
      unfold idealRFibreClass1
      rw [map_zero]
      exact map_zero _
    have h0' : idealRFibreClass1 k G' I W' hyW' 0 = idealRFibreClass1 k G' I V hy 0 := by
      rw [h00]
      unfold idealRFibreClass1
      rw [map_zero]
      exact (map_zero _).symm
    exact (idealRFibreClass1_extRes k G' I h (hW'W hyW') c).symm.trans
      ((idealRFibreClass1_extRes k G' I hW'W hyW' _).symm.trans
        ((congrArg (idealRFibreClass1 k G' I W' hyW') hc').trans h0'))
  · intro W hyW r
    obtain ⟨W', hW'W, hyW', c', hc'⟩ :=
      genClassToR_locally_surjective (idealRho G' I) (kX k (A ⧸ idealJ G' I)) W r y hyW
    obtain ⟨c, hc⟩ := hb.2 (idealRFibreClass1 k G' I W' hyW' c')
    obtain ⟨B, hyB, hBle, hBD, hcon⟩ := hB y (hVD hy) (W' ⊓ V) ⟨hyW', hy⟩
    have hBW' : B ≤ W' := hBle.trans inf_le_left
    have hBV : B ≤ V := hBle.trans inf_le_right
    have hbB := idealRFibreClass1_bijective (k := k) hS B hBD hyB
    have heq : extRes ((Opens.map (idealRho G' I)).monotone hBV) c =
        extRes ((Opens.map (idealRho G' I)).monotone hBW') c' :=
      hbB.1 ((idealRFibreClass1_extRes k G' I hBV hyB c).trans
        (hc.trans (idealRFibreClass1_extRes k G' I hBW' hyB c').symm))
    refine ⟨c, B, hBW'.trans hW'W, hBV, hyB, ?_⟩
    calc Rρ.obj.map (homOfLE (hBW'.trans hW'W)).op r
        = Rρ.obj.map (homOfLE hBW').op (Rρ.obj.map (homOfLE hW'W).op r) := presheaf_map_trans Rρ.obj hBW' hW'W r
      _ = Rρ.obj.map (homOfLE hBW').op (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) W' c') := by
          rw [hc']
      _ = genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) B
            (extRes ((Opens.map (idealRho G' I)).monotone hBW') c') :=
          (genClassToR_natural (idealRho G' I) (kX k (A ⧸ idealJ G' I)) hBW' c').symm
      _ = genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) B
            (extRes ((Opens.map (idealRho G' I)).monotone hBV) c) := by rw [heq]
      _ = Rρ.obj.map (homOfLE hBV).op (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V c) :=
          genClassToR_natural (idealRho G' I) (kX k (A ⧸ idealJ G' I)) hBV c

/-- **The germ maps of `R¹ ρ_* k` are bijective on contractible opens of the Serre locus.** -/
theorem idealROne_rho_germ_bijective
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (V : Opens (TopCat.of (idealW I))) (hVD : (V : Set (idealW I)) ⊆ D)
    [ContractibleSpace (V : Set (idealW I))] (y : idealW I) (hy : y ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I))).obj V y hy) :=
  germ_bijective_of_comp_connected _ V (genClassToR (idealRho G' I) (kX k (A ⧸ idealJ G' I)) V)
    (fun y' hy' => idealGenClassToR_germ_comp_bijective (k := k) hS hB V hVD y' hy') y hy

/-- **The germ maps of `i^*(R¹ σ_* k)` are bijective on contractible opens of the Serre locus.** -/
theorem idealROne_pull_germ_bijective_on (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (V : Opens (TopCat.of (idealW I))) (hVD : (V : Set (idealW I)) ⊆ D)
    [ContractibleSpace (V : Set (idealW I))] (x : idealW I) (hx : x ∈ V) :
    Function.Bijective (TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (idealIncl I)).obj (genR.{0} (curveSigma G') (kX k A)))) V x hx) :=
  germ_bijective_of_stalk_bijective (idealROnePull k G' I) V
    (fun y hy => idealROnePullStalk_bijective hG' hH hcov hS y (fun W' hW' => hB y (hVD hy) W' hW')) x hx
    (idealROne_rho_germ_bijective hS hB V hVD x hx)

/-- **Finite stalks of `R¹ ρ_* k` over the Serre locus.** -/
theorem idealFinite_rOne_rho_stalk [Finite k] (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (z : idealW I) (hz : z ∈ D) :
    Finite (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0})
      (genR.{0} (idealRho G' I) (kX k (A ⧸ idealJ G' I))).obj z) := by
  obtain ⟨V', hzV, -, hVD, hc⟩ := hB z hz ⊤ trivial
  have hb := idealGenClassToR_germ_comp_bijective (k := k) hS hB V' hVD z hzV
  have hr := idealRFibreClass1_bijective (k := k) hS V' hVD (z := z) hzV
  have hiso := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map (idealFibreIso G' I z).hom) (0 + 1)
  have hfH : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (curveSigma G' ⁻¹' ({z.1} : Set (Fin m → ℂ)))))
      (0 + 1)) := finite_H1_curveSigma_fibre_all k G' hG' z.1
  have : Finite (ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (idealRho G' I ⁻¹' ({z} : Set (idealW I))))) (0 + 1)) :=
    @Finite.of_surjective _ _ hfH _ hiso.2
  have : Finite (Ext.{0} (freeOpen ((Opens.map (idealRho G' I)).obj V')) (kX k (A ⧸ idealJ G' I)) 1) :=
    Finite.of_injective _ hr.1
  exact Finite.of_surjective _ hb.2

/-- **Finite stalks of `i^*(R¹ σ_* k)` over the Serre locus.** -/
theorem idealFinite_rOne_pull_stalk [Finite k] (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (z : idealW I) (hz : z ∈ D) :
    Finite (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (idealIncl I)).obj (genR.{0} (curveSigma G') (kX k A)))) z) :=
  @Finite.of_injective _ _ (idealFinite_rOne_rho_stalk (k := k) hG' hS hB z hz) _
    (idealROnePullStalk_bijective hG' hH hcov hS z (fun W' hW' => hB z hz W' hW')).1

variable {p : ℕ} [Fact p.Prime]

/-- The stalks of `R¹ ρ_* 𝔽_p` over the Serre locus are `p`-torsion. -/
theorem idealROne_rho_stalk_nsmul_eq_zero
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (z : idealW I) (hz : z ∈ D)
    (y : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0})
      (genR.{0} (idealRho G' I) (kX (ZMod p) (A ⧸ idealJ G' I))).obj z) : p • y = 0 := by
  obtain ⟨V', hzV, -, hVD, hc⟩ := hB z hz ⊤ trivial
  obtain ⟨c, rfl⟩ := (idealGenClassToR_germ_comp_bijective (k := ZMod p) hS hB V' hVD z hzV).2 y
  have hK : p • 𝟙 (kX (ZMod p) (A ⧸ idealJ G' I)) = 0 := by
    change p • 𝟙 ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt (A ⧸ idealJ G' I))))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ZMod p))) = 0
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, nsmul_id_zmod, Functor.map_zero]
  have e1 := ext_nsmul_eq_zero p hK c
  have h2 : p • genClassToR (idealRho G' I) (kX (ZMod p) (A ⧸ idealJ G' I)) V' c = 0 := by
    rw [← map_nsmul, e1, map_zero]
  have h3 := congrArg (TopCat.Presheaf.germ (genR.{0} (idealRho G' I) (kX (ZMod p) (A ⧸ idealJ G' I))).obj
    V' z hzV) h2
  rw [map_nsmul, map_zero] at h3
  exact h3

/-- The stalks of `i^*(R¹ σ_* 𝔽_p)` over the Serre locus are `p`-torsion. -/
theorem idealROne_pull_stalk_nsmul_eq_zero (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hS : IsSerreFibration (⟨D.restrictPreimage (idealRho G' I), (idealRho G' I).hom.continuous.restrictPreimage⟩ :
      C(idealRho G' I ⁻¹' D, D))) (hB : ContrBasisOn (X := TopCat.of (idealW I)) D)
    (z : idealW I) (hz : z ∈ D)
    (y : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPull (idealIncl I)).obj (genR.{0} (curveSigma G') (kX (ZMod p) A)))) z) : p • y = 0 := by
  apply (idealROnePullStalk_bijective (k := ZMod p) hG' hH hcov hS z (fun W' hW' => hB z hz W' hW')).1
  exact (map_nsmul _ p y).trans ((idealROne_rho_stalk_nsmul_eq_zero hS hB z hz _).trans (map_zero _).symm)

variable (G') {d : ℕ} {g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I}

/-- **The degree-one row on an ideal stratum is a `FrameLocSys` generically, for any Noether projection.** -/
theorem idealStratum1_frameLocSys_of_finite (p : ℕ) [Fact p.Prime]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ∃ δ₀ : MvPolynomial (Fin d) ℂ, δ₀ ≠ 0 ∧ FrameLocSys p δ₀ ((oPush (idealNuHom I g)).obj
      ((oPull (idealIncl I)).obj (genR.{0} (curveSigma G') (kX (ZMod p) A)))) := by
  obtain ⟨h, hh0, hcovν⟩ := exists_isCoveringMapOn_idealNu hg
  obtain ⟨δ, hδ0, hδh, hS⟩ := exists_idealProjComp_serre G' hG' hg hh0
  let O' := complOpen δ
  have hνc := continuous_idealNu I g
  have hcovO : IsCoveringMapOn (idealNu I g) (O' : Set (Fin d → ℂ)) := hcovν.mono fun b hb => hδh b hb
  have hSρ := idealRho_serre_of_proj G' I (idealNu I g) hνc hcovO hS
  have hB : ContrBasisOn (X := TopCat.of (idealW I)) (idealNu I g ⁻¹' (O' : Set (Fin d → ℂ))) := by
    intro y hy W' hyW'
    obtain ⟨V, hV, hyV, hVW, hVO, hc⟩ := exists_contractible_nbhd hνc hcovO O'.isOpen hy W'.isOpen hyW'
    exact ⟨⟨V, hV⟩, hyV, hVW, hVO, hc⟩
  have hf := isFiniteClosed_idealNu hg
  let F : TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of (idealW I)) :=
    (oPull (idealIncl I)).obj (genR.{0} (curveSigma G') (kX (ZMod p) A))
  have hF : ∀ U ∈ contrOpens O', ∀ V : Opens (TopCat.of (idealW I)),
      (V : Set (idealW I)) ⊆ idealNuHom I g ⁻¹' U → Set.InjOn (idealNuHom I g) V → idealNuHom I g '' V = U →
      ∀ x (hx : x ∈ V), Function.Bijective (F.presheaf.germ V x hx) := by
    intro U hU V hVU hinj himg x hx
    have : ContractibleSpace (U : Set (Fin d → ℂ)) := hU.2.2
    have hVO : (V : Set (idealW I)) ⊆ idealNu I g ⁻¹' (O' : Set (Fin d → ℂ)) := fun y hy => hU.1 (hVU hy)
    have : ContractibleSpace (V : Set (idealW I)) :=
      sheet_contractible hνc hcovO V.isOpen hVO hinj himg
    exact idealROne_pull_germ_bijective_on hG' hH hcov hSρ hB V hVO x hx
  have hBb := push_bijective_basis (idealNuHom I g) F hf O'.isOpen hcovO (contrOpens O') (contrOpens_basis O') hF
  refine ⟨δ, hδ0, {U | U ∈ contrOpens O' ∧ ∀ y' (hy' : y' ∈ U),
      Function.Bijective (TopCat.Presheaf.germ ((oPush (idealNuHom I g)).obj F).obj U y' hy')},
    fun U hU => hU.1, ?_, ?_, ?_, ?_⟩
  · intro y hy W hyW
    obtain ⟨U, hU, hyU, hUW, hbij⟩ := hBb y hy W hyW
    exact ⟨U, ⟨hU, hbij⟩, hyU, hUW⟩
  · intro U hU y hy
    exact hU.2 y hy
  · intro y hy
    exact finite_push_stalk (idealNuHom I g) F hf y fun x hx =>
      idealFinite_rOne_pull_stalk (k := ZMod p) hG' hH hcov hSρ hB x
        (by change idealNu I g x ∈ (O' : Set (Fin d → ℂ)); rw [show idealNu I g x = y from hx]; exact hy)
  · intro y hy t
    exact push_stalk_nsmul_eq_zero (p := p) (idealNuHom I g) F hf y
      (fun x hx s => idealROne_pull_stalk_nsmul_eq_zero hG' hH hcov hSρ hB x
        (by change idealNu I g x ∈ (O' : Set (Fin d → ℂ)); rw [show idealNu I g x = y from hx]; exact hy) s) t

variable (I)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
