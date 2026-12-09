module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientUnit
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationHomologyEquiv
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplyConnected
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.SingularComplex
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Unit
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Topology.Homotopy.SimplyConnected.FinitelyGeneratedHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The FS unit is a `ℤ_(p)`-homology equivalence on finite-type simply connected inputs

Algebra (`SLoc`): a homomorphism `φ : A → B` is an `SP p`-localization when every kernel element is
`SP p`-torsion and every element of `B` becomes an image after multiplying by some `s ∈ SP p`.
`bijective_of_sLoc`: if `u : A → B` and `f : A → C` are both `SP p`-localizations into `SP p`-local
groups and `g ∘ u = f`, then `g` is bijective. Both available descriptions of localizations are
converted: `sLoc_of_lTensor` (`ℤ_(p) ⊗ φ` bijective, `ℤ_(p) = (SP p)⁻¹ℤ`) and
`sLoc_of_tensorEquiv` (an equivalence `A ⊗ Localization.AtPrime (p) ≃ C` sending `a ⊗ 1 ↦ φ a`).
-/

open CategoryTheory Limits AlgebraicTopology Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.SerreSS
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

variable (p : ℕ) [Fact p.Prime]

section Algebra

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- `φ` is an `SP p`-localization map (kernel `SP p`-torsion, cokernel `SP p`-torsion). -/
def SLoc (φ : A →+ B) : Prop :=
  (∀ a, φ a = 0 → ∃ s ∈ ArithmeticFracture.SP p, s • a = 0) ∧
    ∀ b, ∃ s ∈ ArithmeticFracture.SP p, ∃ a, s • b = φ a

/-- **Comparison of localizations.** -/
theorem bijective_of_sLoc (u : A →+ B) (f : A →+ C) (g : B →+ C) (hgu : ∀ a, g (u a) = f a)
    (hu : SLoc p u) (hf : SLoc p f)
    (hB : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) B)
    (hC : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) C) : Function.Bijective g := by
  refine ⟨fun b b' hbb => ?_, fun c => ?_⟩
  · have key : ∀ b, g b = 0 → b = 0 := by
      intro b hb
      obtain ⟨s, hs, a, ha⟩ := hu.2 b
      have : f a = 0 := by rw [← hgu, ← ha, map_zsmul, hb, smul_zero]
      obtain ⟨t, ht, hta⟩ := hf.1 a this
      have h1 : (t * s) • b = 0 := by rw [mul_smul, ha, ← map_zsmul, hta, map_zero]
      exact (hB (t * s) (Submonoid.mul_mem _ ht hs)).1 (h1.trans (smul_zero _).symm)
    exact sub_eq_zero.1 (key _ (by rw [map_sub, hbb, sub_self]))
  · obtain ⟨s, hs, a, ha⟩ := hf.2 c
    obtain ⟨b, hb⟩ := (hB s hs).2 (u a)
    refine ⟨b, (hC s hs).1 ?_⟩
    simp only at hb ⊢
    rw [← map_zsmul, hb, hgu, ha]

/-- Torsion for the prime complement gives `SP p`-torsion. -/
theorem natAbs_mem_SP {c : ℤ} (hc : c ∈ (PLocal.P p).primeCompl) :
    (c.natAbs : ℤ) ∈ ArithmeticFracture.SP p := by
  have hnd : ¬ (p : ℤ) ∣ c := fun h => hc (Ideal.mem_span_singleton.2 h)
  have hc0 : c ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  refine (LocalizationCalculus.mem_Spos p _).2 ⟨by positivity, fun h => hnd ?_⟩
  exact (Int.dvd_natAbs.1 h)

theorem natAbs_smul_eq_zero {M : Type*} [AddCommGroup M] {c : ℤ} {a : M} (h : c • a = 0) :
    ((c.natAbs : ℤ)) • a = 0 := by
  rcases Int.natAbs_eq c with hc | hc
  · rw [← hc]; exact h
  · rw [show ((c.natAbs : ℤ)) = -c by omega, neg_smul, h, neg_zero]

section Gen

variable {𝕜 : Type*} [CommRing 𝕜] {M N P : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N] [AddCommGroup P]

/-- Generic: kernel and cokernel torsion from bijectivity of `S⁻¹𝕜 ⊗ φ`. -/
theorem torsion_of_lTensor (S : Submonoid 𝕜) (φ : M →ₗ[𝕜] N)
    (h : Function.Bijective (φ.lTensor (LocalizationCalculus.R S))) :
    (∀ a, φ a = 0 → ∃ s ∈ S, s • a = 0) ∧ ∀ b, ∃ s ∈ S, ∃ a, s • b = φ a := by
  have hsq : ∀ a, φ.lTensor (LocalizationCalculus.R S) (LocalizationCalculus.unit S M a) =
      LocalizationCalculus.unit S N (φ a) := fun a => by simp [LocalizationCalculus.unit]
  refine ⟨fun a ha => ?_, fun b => ?_⟩
  · have h0 : LocalizationCalculus.unit S M a = LocalizationCalculus.unit S M 0 :=
      h.1 (by rw [hsq, ha, map_zero, map_zero, map_zero])
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := S) h0
    rw [smul_zero, Submonoid.smul_def] at hc
    exact ⟨c, c.2, hc⟩
  · obtain ⟨x, hx⟩ := h.2 (LocalizationCalculus.unit S N b)
    obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj S (LocalizationCalculus.unit S M) x
    have hac' := congrArg (φ.lTensor (LocalizationCalculus.R S)) hac
    simp only [Submonoid.smul_def] at hac'
    rw [hsq, LinearMap.map_smul, hx, ← LinearMap.map_smul] at hac'
    obtain ⟨c', hc'⟩ := IsLocalizedModule.exists_of_eq (S := S) hac'
    simp only [Submonoid.smul_def] at hc'
    refine ⟨c' * c, Submonoid.mul_mem _ c'.2 c.2, (c' : 𝕜) • a, ?_⟩
    rw [mul_smul, hc', LinearMap.map_smul]

/-- Generic: kernel and cokernel torsion from `M ⊗ L ≃ P`, `L` a localization at `T`. -/
theorem torsion_of_tensorEquiv (T : Submonoid 𝕜) (L : Type*) [CommRing L] [Algebra 𝕜 L]
    [IsLocalization T L] (φ : M →+ P) (ψ : M ⊗[𝕜] L ≃+ P) (hψ : ∀ a, ψ (a ⊗ₜ 1) = φ a) :
    (∀ a, φ a = 0 → ∃ s ∈ T, s • a = 0) ∧ ∀ y, ∃ s ∈ T, ∃ a, ψ (s • ψ.symm y) = φ a := by
  let ι : M →ₗ[𝕜] L ⊗[𝕜] M := TensorProduct.mk 𝕜 L M 1
  have hloc : IsLocalizedModule T ι :=
    (isLocalizedModule_iff_isBaseChange T L ι).mpr (TensorProduct.isBaseChange 𝕜 M L)
  let κ : L ⊗[𝕜] M ≃ₗ[𝕜] M ⊗[𝕜] L := TensorProduct.comm 𝕜 L M
  have hκ : ∀ a, ψ (κ (ι a)) = φ a := fun a => by
    change ψ (TensorProduct.comm 𝕜 L M (1 ⊗ₜ a)) = _
    rw [TensorProduct.comm_tmul, hψ]
  refine ⟨fun a ha => ?_, fun y => ?_⟩
  · have h0 : ι a = ι 0 := κ.injective (ψ.injective (by rw [hκ, ha, map_zero, map_zero, map_zero]))
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := T) h0
    rw [smul_zero, Submonoid.smul_def] at hc
    exact ⟨c, c.2, hc⟩
  · obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj T ι (κ.symm (ψ.symm y))
    refine ⟨c, c.2, a, ?_⟩
    rw [← hκ, ← hac]
    simp only [Submonoid.smul_def, map_smul, LinearEquiv.apply_symm_apply]

end Gen

/-- From bijectivity of `ℤ_(p) ⊗ φ`. -/
theorem sLoc_of_lTensor [inst : Module ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p))]
    (φ : A →ₗ[ℤ] B)
    (h : Function.Bijective (φ.lTensor (LocalizationCalculus.R (ArithmeticFracture.SP p)))) :
    SLoc p φ.toAddMonoidHom := by
  obtain rfl : inst = (OreLocalization.instModuleOfIsScalarTower :
      Module ℤ (LocalizationCalculus.R (ArithmeticFracture.SP p))) := Subsingleton.elim _ _
  exact torsion_of_lTensor (ArithmeticFracture.SP p) φ h

/-- From an equivalence `A ⊗ ℤ_(p) ≃ C` sending `a ⊗ 1 ↦ φ a`. -/
theorem sLoc_of_tensorEquiv [inst : Module ℤ (PLocal.R p)] (φ : A →+ C) (ψ : A ⊗[ℤ] PLocal.R p ≃+ C)
    (hψ : ∀ a, ψ (a ⊗ₜ 1) = φ a) : SLoc p φ := by
  obtain rfl : inst = (Algebra.toModule : Module ℤ (PLocal.R p)) := Subsingleton.elim _ _
  obtain ⟨hk, hs⟩ := torsion_of_tensorEquiv (PLocal.P p).primeCompl (PLocal.R p) φ ψ hψ
  refine ⟨fun a ha => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, hca⟩ := hk a ha
    exact ⟨c.natAbs, natAbs_mem_SP p hc, natAbs_smul_eq_zero hca⟩
  · obtain ⟨c, hc, a, hca⟩ := hs y
    have e1 : c • y = φ a := by
      rw [← hca, map_zsmul, AddEquiv.apply_symm_apply]
    refine ⟨c.natAbs, natAbs_mem_SP p hc, ?_⟩
    rcases Int.natAbs_eq c with h | h
    · exact ⟨a, by rw [← h]; exact e1⟩
    · refine ⟨-a, ?_⟩
      rw [show ((c.natAbs : ℤ)) = -c by omega, neg_smul, e1, map_neg]

end Algebra

section Theta

open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

theorem sffc_map_eq {N X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (f : C(X, Y)) (h : f x = y) (a : HomotopyGroup N X x) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f h a = HomotopyGroup.map f h a := by
  induction a using Quotient.inductionOn
  exact rfl

/-- **The `𝒫_p` unit is a `ℤ_(p)`-homology isomorphism** for a simplicial set `K` whose
realization is simply connected with finitely generated integral homology. Proof: `|K| → 𝒫_p K`
extends (strictly, `exists_extension`) over the strict localization unit `η : |K| → L_{SP p}|K|`
to `g : L_{SP p}|K| → 𝒫_p K`; on `π_{k+2}` both `η` and the unit are `SP p`-localizations
(`SimplyConnectedRComparison` for `η`, `pU_endpoint_general` for the unit), hence `g` is a weak
homotopy equivalence, and `H(unit) = H(g) ∘ H(η)` with `H(η; ℤ_(p))` an isomorphism. -/
theorem isIso_homology_thetaPU (K : SSet.{u}) (x : K _⦋0⦌) [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} (RP.{u} p)) n).obj
      (ModuleCat.of (RP.{u} p) (RP.{u} p))).map (TopCat.ofHom (ModP.thetaPU p K).hom)) := by
  obtain ⟨hψ, hSC, hloc⟩ := ModP.pU_endpoint_general p K x hH
  let X : PtSp.{u} := ⟨SSet.toTop.obj K, ModP.vPt K x⟩
  have : SimplyConnectedSpace X.carrier := inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj K))
  have hXw : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} ({X.base} : Set X.carrier) := ModP.isClosedHEP_real K _
  have hXc : HasPointedCWType X.carrier X.base := ModP.hasPointedCWType_real K _
  obtain ⟨hLsc, ⟨hLcw, -⟩, hLloc, hHη, -⟩ := strict_localization_unit_properties.{u}
    (ArithmeticFracture.SP p) X hXw hXc
  let z₀ := (ModP.thetaPU p K).hom (ModP.vPt K x)
  let f : C(X.carrier, ModP.PUp p K) := (ModP.thetaPU p K).hom
  have hZ : IsSLocalHigh (ArithmeticFracture.SP p) z₀ := fun s hs k =>
    ((isLocalMul_iff (ArithmeticFracture.SP p) _).2 (hloc k)) s hs
  obtain ⟨g, hg0, hgη⟩ := exists_extension.{u} (ArithmeticFracture.SP p) z₀ X hZ f rfl
  let η := eta.{u} (ArithmeticFracture.SP p) X
  have hηb : η X.base = lsBase.{u} (ArithmeticFracture.SP p) X := rfl
  -- `g` is a weak homotopy equivalence
  have hπ : ∀ k : ℕ, Function.Bijective
      (HomotopyGroup.map (N := Fin (k + 2)) g hg0) := by
    intro k
    let u := MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) η hηb)
    let fk := MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) (x := X.base) f rfl)
    let gk := MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) g hg0)
    have hu : SLoc p u := sLoc_of_lTensor p u.toIntLinearMap
      (SimplyConnectedRComparison.bijective_lTensor_homotopyGroup (ArithmeticFracture.SP p) η
        X.base _ hηb hXc hLcw hHη k)
    obtain ⟨ψ, hψk⟩ := hψ k
    have hf : SLoc p fk := sLoc_of_tensorEquiv p fk ψ (fun a => by
      rw [hψk]
      exact congrArg Additive.ofMul (sffc_map_eq f rfl _))
    have hgu : ∀ a, gk (u a) = fk a := fun a =>
      congrArg Additive.ofMul (congrFun (HomotopyGroup.map_comp_map_of_comp_eq hgη hg0 hηb rfl)
        (Additive.toMul a))
    have hB : LocalizationCalculus.IsLocal (ArithmeticFracture.SP p)
        (Additive (π_ (k + 2) (LS.{u} (ArithmeticFracture.SP p) X) (lsBase.{u} (ArithmeticFracture.SP p) X))) :=
      (isLocalMul_iff (ArithmeticFracture.SP p) _).1 fun s hs => hLloc s hs k
    have hb := bijective_of_sLoc p u fk gk hgu hu hf hB (hloc k)
    exact (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective
  have hgw : g.IsWeakHomotopyEquivalence := by
    have : SimplyConnectedSpace (ModP.PUp p K) := hSC
    refine (ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective
      (lsBase.{u} (ArithmeticFracture.SP p) X)).2 fun m => ?_
    refine StableAdams.ArithmeticFractureSquare.BKCompleteness.bijective_map_of_eq g hg0 ?_
    rcases m with _ | _ | k
    · have : Subsingleton (HomotopyGroup (Fin 0) (LS.{u} (ArithmeticFracture.SP p) X)
          (lsBase.{u} (ArithmeticFracture.SP p) X)) :=
        StableAdams.ArithmeticFractureSquare.BKCompleteness.subsingleton_homotopyGroup_zero_of_pathConnected _
      have : Subsingleton (HomotopyGroup (Fin 0) (ModP.PUp p K) z₀) :=
        StableAdams.ArithmeticFractureSquare.BKCompleteness.subsingleton_homotopyGroup_zero_of_pathConnected _
      exact StableAdams.ArithmeticFractureSquare.BKCompleteness.bijective_of_subsingleton _
    · have : Subsingleton (HomotopyGroup (Fin 1) (LS.{u} (ArithmeticFracture.SP p) X)
          (lsBase.{u} (ArithmeticFracture.SP p) X)) :=
        SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
      have : Subsingleton (HomotopyGroup (Fin 1) (ModP.PUp p K) z₀) :=
        SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
      exact StableAdams.ArithmeticFractureSquare.BKCompleteness.bijective_of_subsingleton _
    · exact hπ k
  -- homology of `g`
  have hqg := StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _
    (StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakEquivalence_toSSet_map' g hgw) (RP.{u} p)
  have hHg : IsIso (((singularHomologyFunctor (ModuleCat.{u} (RP.{u} p)) n).obj
      (ModuleCat.of (RP.{u} p) (RP.{u} p))).map (TopCat.ofHom g)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (hqg.quasiIsoAt n)
  have hcomp : TopCat.ofHom (ModP.thetaPU p K).hom =
      (TopCat.ofHom η : TopCat.of X.carrier ⟶ TopCat.of (LS.{u} (ArithmeticFracture.SP p) X)) ≫
        TopCat.ofHom g := by
    apply TopCat.hom_ext
    exact hgη.symm
  rw [hcomp, Functor.map_comp]
  have := hHη n
  infer_instance

/-- Finite type passes from `K` to its Kan replacement `SR K = Sing |K|`. -/
theorem finite_singH_SR (K : SSet.{u})
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (n : ℕ) :
    Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ)
      (TopCat.of (SSet.toTop.obj (RigidReedyU.PLoc.SR.obj K))) n) := by
  have h0 := (StableAdams.RetractiveQuotientConnectivity.moduleFinite_singH_real_iff (ULift.{u} ℤ) K n).1 (hH n)
  have := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit (ULift.{u} ℤ) K n
  exact (StableAdams.RetractiveQuotientConnectivity.moduleFinite_singH_real_iff (ULift.{u} ℤ) _ n).2
    (StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration.fgm_of_iso
      (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) _ n)) h0)

/-- A vertex of `SR K` for nonempty `|K|`. -/
def srVertex (K : SSet.{u}) [Nonempty (SSet.toTop.obj K)] : (RigidReedyU.PLoc.SR.obj K) _⦋0⦌ :=
  TopCat.toSSetObj₀Equiv.symm (Classical.arbitrary _)

/-- **The literal FS unit `ηFS_K = (K → Sing |K|) ≫ ϑ_{Sing |K|}` is a `ℤ_(p)`-quasi-isomorphism**
for every `K` whose realization is simply connected with finitely generated integral homology. -/
theorem quasiIso_ηFS (K : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n)) :
    QuasiIso (SSet.chainComplexMap ((RigidReedyU.SecU.ηFS p).app K) (ModuleCat.of (RP.{u} p) (RP.{u} p))) := by
  let K' := RigidReedyU.PLoc.SR.obj K
  have : SimplyConnectedSpace (SSet.toTop.obj K') := simplyConnected_real_sing (SSet.toTop.obj K)
  have hH' := finite_singH_SR K hH
  have hθ : QuasiIso (SSet.chainComplexMap (TopCat.toSSet.map (ModP.thetaPU p K'))
      (ModuleCat.of (RP.{u} p) (RP.{u} p))) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homology_thetaPU p K' (srVertex K) hH' n
  have hu := fun L : SSet.{u} => StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence
    (sSetTopAdj.unit.app L) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit L) (RP.{u} p)
  have hu1 := hu K
  have hu2 := hu K'
  change QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K ≫
    (sSetTopAdj.unit.app K' ≫ TopCat.toSSet.map (ModP.thetaPU p K'))) _)
  rw [StableAdams.ArithmeticFractureSquare.SimplicialFiltration.chainComplexMap_comp', StableAdams.ArithmeticFractureSquare.SimplicialFiltration.chainComplexMap_comp']
  have h23 : QuasiIso (SSet.chainComplexMap (sSetTopAdj.unit.app K') (ModuleCat.of (RP.{u} p) (RP.{u} p)) ≫
      SSet.chainComplexMap (TopCat.toSSet.map (ModP.thetaPU p K')) (ModuleCat.of (RP.{u} p) (RP.{u} p))) :=
    quasiIso_comp _ _ (hφ := hu2) (hφ' := hθ)
  exact quasiIso_comp _ _ (hφ := hu1) (hφ' := h23)

/-- **The FS image of a finite-type simply connected `K`**: connected, with simply connected
realization and `SP p`-local positive-degree integral homology. -/
theorem good_FS (K : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n)) :
    ((RigidReedyU.SecU.FS p).obj K).IsConnected ∧
      SimplyConnectedSpace (SSet.toTop.obj ((RigidReedyU.SecU.FS p).obj K)) ∧
      ∀ k, LocalizationCalculus.IsLocal (ArithmeticFracture.SP p) (HZ ((RigidReedyU.SecU.FS p).obj K) (k + 1)) := by
  let K' := RigidReedyU.PLoc.SR.obj K
  have : SimplyConnectedSpace (SSet.toTop.obj K') := simplyConnected_real_sing (SSet.toTop.obj K)
  obtain ⟨-, hSC, hloc⟩ := ModP.pU_endpoint_general p K' (srVertex K) (finite_singH_SR K hH)
  obtain ⟨hc, hl⟩ := posLocal_sing p (ModP.PUp p K') _ hloc
  exact ⟨hc, simplyConnected_real_sing (ModP.PUp p K'), hl⟩

end Theta

end StableAdams.ArithmeticFractureSquare.SerreLocal
