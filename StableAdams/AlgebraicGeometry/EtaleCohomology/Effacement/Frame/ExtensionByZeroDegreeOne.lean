/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.FrameTargetDegreeOne
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Existence
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.CokernelExtensionByZero
import StableAdams.Topology.Sheaves.ExtensionByZero.GlobalSectionsPullback
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConnectingClass
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree one for `j_! j^*` of a frame local system around primes over `{δ = 0}`

**`jShriek_etKill_one_boundary`**: let `R` be a `FrameLocSys` on `{δ ≠ 0}`. A degree-one class `z` of the pullback of
`j_! j^* R` to an étale neighbourhood `R'` of `ℂ^m` dies étale-locally around every prime `𝔮` of `R'` containing `δ`.

* the actual frame cover of `R` (`exists_frame_of_locSys`, `exists_frame_model`) gives the frame
  embedding `φ : j_! j^* R ↪ π̄_*(j'_! G)` with cokernel `Q`;
* the image of `z` in `π̄_*(j'_! G)` dies (`frame_etKill_target_one`), so `z` becomes the connecting image of
  a degree-zero class `b` of `Q` (`pullTop_remainder`);
* `Q ≅ j_! j^* Q` is a `FrameLocSys` (`isIso_frameCoker_ι`, `frameCoker_frameLocSys`), so `b` dies
  on a connected principal neighbourhood of `𝔮` (`exists_away_preconnected_over`), which meets the preimage of
  `{δ = 0}` because `δ ∈ 𝔮` (`jShriek_pull_sections_eq_zero`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement


variable {m : ℕ} (p : ℕ) [Fact p.Prime] (δ : MvPolynomial (Fin m) ℂ)

set_option maxHeartbeats 4000000 in
/-- **Degree-one killing of `j_! j^* R` around boundary primes.** For a `FrameLocSys` `R` on `{δ ≠ 0}` (`δ ≠ 0`) and
`IHk p (m + 1)`, every degree-one class of the pullback of `j_! j^* R` to an étale neighbourhood `R'` of `ℂ^m` dies
along an étale `R' → R''` with a prime over any prime `𝔮` containing `δ`. -/
theorem jShriek_etKill_one_boundary (hIH : IHk p (m + 1)) (hδ : δ ≠ 0) (R : OSh (TopCat.of (Fin m → ℂ)))
    (hR : FrameLocSys p δ R) (R' : Type) [CommRing R'] [Algebra (MvPolynomial (Fin m) ℂ) R']
    [Algebra.Etale (MvPolynomial (Fin m) ℂ) R'] :
    letI : Algebra ℂ R' :=
      ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
    haveI : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    ∀ (z : Ext.{0} (topFree (TopCat.of (AffPt R'))) ((oPull (etPt (m := m) (R' := R'))).obj
        (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) R))) 1)
      (𝔮 : Ideal R') [𝔮.IsPrime], algebraMap (MvPolynomial (Fin m) ℂ) R' δ ∈ 𝔮 →
      ∃ (R'' : Type) (_ : CommRing R'') (_ : Algebra R' R'') (_ : Algebra.Etale R' R'') (Q : Ideal R'')
        (_ : Q.IsPrime), Q.comap (algebraMap R' R'') = 𝔮 ∧
        (letI : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
        haveI : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) z = 0) := by
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z 𝔮 _ hδ𝔮
  have hR' := hR
  obtain ⟨Bs, hBs, hbasis, hbij, hfin, htor⟩ := hR
  obtain ⟨r, W, g, hWa, hgf, hge, hgs, ⟨τ⟩⟩ := exists_frame_of_locSys δ p hδ R Bs hBs hbasis hbij hfin htor
  have : IsAffine W.left := hWa
  have : AlgebraicGeometry.IsFinite g.left := hgf
  have : Etale g.left := hge
  obtain ⟨S, hS, hfinS, hden⟩ := exists_frame_model δ g
  let Gab := AddCommGrpCat.of (Fin r → ZMod p)
  let φ := frameEmbedBd δ g hS hden hfinS R Gab τ
  have hmono : Mono φ := mono_frameEmbedBd δ g hS hden hfinS R Gab τ hgs
  have hB := frame_etKill_target_one δ g hS hfinS hIH r
  obtain ⟨R₁, i1, i2, i3, Q₁, hQ₁, hQ₁c, hk1⟩ := hB R'
    (z.comp (Ext.mk₀ ((oPull (etPt (m := m) (R' := R'))).map φ)) (add_zero _)) 𝔮
  let _ : Algebra ℂ R₁ := ((algebraMap R' R₁).comp (algebraMap ℂ R')).toAlgebra
  have : IsScalarTower ℂ R' R₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  -- the frame short exact sequence and the remainder
  let Sc := ShortComplex.mk φ (cokernel.π φ) (cokernel.condition φ)
  have hSc : Sc.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel Sc (cokernelIsCokernel φ)) hmono
      (inferInstance : Epi (cokernel.π φ))
  have : (oPull (etPt (m := m) (R' := R'))).Additive := FiniteAnalytic.additive_oPull _
  have : PreservesFiniteLimits (oPull (etPt (m := m) (R' := R'))) := FiniteAnalytic.preservesFiniteLimits_oPull _
  have : PreservesFiniteColimits (oPull (etPt (m := m) (R' := R'))) :=
    FiniteAnalytic.preservesFiniteColimits_oPull _
  have hSP : (Sc.map (oPull (etPt (m := m) (R' := R')))).ShortExact := hSc.map_of_exact _
  obtain ⟨b, hb⟩ := pullTop_remainder hSP z (ptHom (IsScalarTower.toAlgHom ℂ R' R₁)) hk1
  -- the connected principal neighbourhood
  have : Algebra.FiniteType (MvPolynomial (Fin m) ℂ) R' := inferInstance
  have : Algebra.FiniteType ℂ R' := Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
  have : Algebra.FiniteType ℂ R₁ := Algebra.FiniteType.trans (S := R') inferInstance inferInstance
  obtain ⟨f, hfQ, hpc, x₀, hx₀⟩ := exists_away_preconnected_over R₁ Q₁
  let R₂ := Localization.Away f
  let _ : Algebra ℂ R₂ := ((algebraMap R₁ R₂).comp (algebraMap ℂ R₁)).toAlgebra
  have : @IsScalarTower ℂ R₁ R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : PreconnectedSpace (AffPt R₂) := hpc
  let h₂ := ptHom (IsScalarTower.toAlgHom ℂ R₁ R₂)
  let h₁ := ptHom (IsScalarTower.toAlgHom ℂ R' R₁)
  let e' := etPt (m := m) (R' := R')
  let Qc := cokernel φ
  have hι : IsIso (kernel.ι (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Qc)) :=
    isIso_frameCoker_ι δ g hS hden hfinS R Gab τ
  let Gm := h₂ ≫ h₁ ≫ e'
  let Φ : (oPull Gm).obj (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Qc)) ≅
      (oPull h₂).obj ((oPull h₁).obj ((oPull e').obj Qc)) :=
    (oPull Gm).mapIso (asIso (kernel.ι _)) ≪≫ (pullCompIso h₂ (h₁ ≫ e')).app Qc ≪≫
      (oPull h₂).mapIso ((pullCompIso h₁ e').app Qc)
  have hx0 : Gm x₀ ∉ (complOpen δ : Set (Fin m → ℂ)) := by
    have hmem : algebraMap R' R₁ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ) ∈ Q₁ := by
      rw [← hQ₁c] at hδ𝔮
      exact hδ𝔮
    intro h
    apply h
    have key : MvPolynomial.eval (Gm x₀) δ =
        x₀ (algebraMap R₁ R₂ (algebraMap R' R₁ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ))) := by
      rw [show x₀ (algebraMap R₁ R₂ (algebraMap R' R₁ (algebraMap (MvPolynomial (Fin m) ℂ) R' δ))) =
        x₀ (((IsScalarTower.toAlgHom ℂ R₁ R₂).comp ((IsScalarTower.toAlgHom ℂ R' R₁).comp
          (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) R'))) δ) from rfl, AffPt.apply_q_eq_eval]
      rfl
    rw [key]
    exact hx₀ _ hmem
  have hall : ∀ c : Ext.{0} (topFree (TopCat.of (AffPt R₂))) ((oPull Gm).obj
      (kernel (cUnit (zIncl (Bs := TopCat.of (Fin m → ℂ)) (complOpen δ : Set (Fin m → ℂ))ᶜ) Qc))) 0, c = 0 := by
    intro c
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
    have h0 := jShriek_pull_sections_eq_zero p δ Qc (frameCoker_frameLocSys p δ g hS hden hfinS R Gab
      (AddEquiv.refl _) τ hR') Gm x₀ hx0 (topSectionsEquiv _ _ a)
    have ha : a = 0 := (topSectionsEquiv _ _).injective (h0.trans (map_zero _).symm)
    rw [ha, Ext.mk₀_zero]
  have hb2 : pullTop h₂ b = 0 := by
    have e1 : pullTop h₂ b = ((pullTop h₂ b).comp (Ext.mk₀ Φ.inv) (add_zero 0)).comp (Ext.mk₀ Φ.hom) (add_zero 0) := by
      rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
    rw [e1, hall ((pullTop h₂ b).comp (Ext.mk₀ Φ.inv) (add_zero 0)), Ext.zero_comp]
  have : (oPull h₁).Additive := FiniteAnalytic.additive_oPull _
  have : PreservesFiniteLimits (oPull h₁) := FiniteAnalytic.preservesFiniteLimits_oPull _
  have : PreservesFiniteColimits (oPull h₁) := FiniteAnalytic.preservesFiniteColimits_oPull _
  have hz : pullTop h₂ (pullTop h₁ z) = 0 := by
    rw [← hb, pullTop_comp_extClass h₂ (hSP.map_of_exact (oPull h₁)), hb2, Ext.zero_comp]
  -- the composite étale neighbourhood
  have hdisj : Disjoint (Submonoid.powers f : Set R₁) Q₁ := (Ideal.disjoint_powers_iff_notMem_of_isPrime f).2 hfQ
  have hQ₂ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) R₂ Q₁ hQ₁ hdisj
  have hQ₂c := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) R₂ hQ₁ hdisj
  have : Algebra.Etale R₁ R₂ := inferInstance
  let _ : Algebra R' R₂ := ((algebraMap R₁ R₂).comp (algebraMap R' R₁)).toAlgebra
  have : @IsScalarTower R' R₁ R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale R' R₂ := Algebra.Etale.comp R' R₁ R₂
  have : @IsScalarTower ℂ R' R₂ Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨R₂, inferInstance, inferInstance, inferInstance, Q₁.map (algebraMap R₁ R₂), hQ₂, ?_, ?_⟩
  · change (Q₁.map (algebraMap R₁ R₂)).comap ((algebraMap R₁ R₂).comp (algebraMap R' R₁)) = 𝔮
    rw [← Ideal.comap_comap]
    change ((Q₁.map (algebraMap R₁ R₂)).under R₁).comap (algebraMap R' R₁) = 𝔮
    rw [hQ₂c, hQ₁c]
  · have hc : ptHom (IsScalarTower.toAlgHom ℂ R' R₂) = h₂ ≫ h₁ := by
      ext χ a
      rfl
    change pullTop (ptHom (IsScalarTower.toAlgHom ℂ R' R₂)) z = 0
    rw [hc, ← pullTop_comp_eq_zero_iff]
    exact hz

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
