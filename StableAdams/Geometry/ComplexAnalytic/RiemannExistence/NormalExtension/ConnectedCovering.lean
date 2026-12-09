module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.AlgebraForm
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.CoverModel
import StableAdams.Topology.Covering.Proper
import StableAdams.RingTheory.Etale.FiberCount.Components
import StableAdams.RingTheory.Etale.FiberCount.ReducedFiber
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.UnibranchFillingUnique
import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
import StableAdams.RingTheory.Etale.FiberCount.GenericCount
import StableAdams.RingTheory.Etale.FiberCount.NormalBase
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.BranchedCover.Unibranch
import StableAdams.AlgebraicGeometry.Analytification.ZariskiDense
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension of algebraizations from a basic open over a normal base

Let `B` be an integrally closed domain of finite type over `ℂ` and `h ∈ B` nonzero. Assume
`RiemannExistenceAffine (specOver B[1/h])` and the unibranch premise `NormalUnibranch`.

**`coverModel_connected`**: every preconnected nonempty finite covering `fA : E → AffPt B` is,
compatibly, `AffPt C → AffPt B` for a finite étale `B`-algebra `C`.

The proof has the following steps.
* Restrict `E` over `{h ≠ 0}` and algebraize by a finite étale `B[1/h]`-algebra `C_U`
  (`algebraization_of_riemannExistence`). The restriction `E_U` is preconnected by unibranchness, so
  `C_U` has a unique minimal prime `𝔭` (`subsingleton_minimalPrimes`). Set `D = C_U ⧸ 𝔭`.
* `exists_normal_model`: an integrally closed domain `C`, finite over `B`, with a closed continuous
  surjection `ρ` from `{w ∈ AffPt C | w h ≠ 0}` to `AffPt D`.
* Counting: generic fibres of `C` have `[Frac C : Frac B]` points, which is the fibre size `k` of
  `E`. Fibres of `C` over `{h ≠ 0}` have at most that many points, so `ρ` is bijective, hence a
  homeomorphism.
* `exists_homeomorph_of_unibranch` extends the identification to `E ≃ₜ AffPt C`. Both
  sides are unibranch over `{h = 0}`: `E` because it covers the normal `AffPt B`, and `AffPt C`
  because `C` is normal.
* `C` is étale over `B` by `etale_of_finrank_le_card`, since its fibres are those of `E`.
-/

noncomputable section

open Set Topology Filter StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

/-- Localizations of finite-type algebras away from an element are of finite type. -/
lemma finiteType_away (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (h : B) :
    Algebra.FiniteType ℂ (Localization.Away h) := by
  have : Algebra.FiniteType B (Localization.Away h) :=
    RingHom.finiteType_algebraMap.1 (RingHom.finiteType_holdsForLocalizationAway _ h)
  exact Algebra.FiniteType.trans (S := B) inferInstance this

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **Extension of algebraizations for connected coverings.** -/
theorem coverModel_connected (hUB : NormalUnibranch) (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [IsIntegrallyClosed B] [Algebra.FiniteType ℂ B] {h : B} (hh : h ≠ 0)
    (hRE : RiemannExistenceAffine (specOver (Localization.Away h)))
    (E : Type) [TopologicalSpace E] [PreconnectedSpace E] [Nonempty E] (fA : E → AffPt B)
    (hcov : IsCoveringMap fA) (hfin : ∀ z, (fA ⁻¹' {z}).Finite) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : B →ₐ[ℂ] C),
      θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧ ∃ eC : AffPt C ≃ₜ E, ∀ w, fA (eC w) = AffPt.comap θ w := by
  classical
  -- the base
  set Bh := Localization.Away h
  have : IsIntegrallyClosed Bh :=
    isIntegrallyClosed_of_isLocalization Bh (Submonoid.powers h)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
  have : IsDomain Bh := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers h) (S := Bh)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
  have : Algebra.FiniteType ℂ Bh := finiteType_away B h
  have : PreconnectedSpace (AffPt B) := preconnectedSpace_affPt B
  have hsurj : Function.Surjective fA := surjective_of_isCoveringMap hcov hfin
  have : T2Space (AffPt B) := (locallyCompact_t2_affPt B).1
  have : LocallyCompactSpace (AffPt B) := (locallyCompact_t2_affPt B).2
  have hT2E : T2Space E := t2Space_of_isSeparatedMap hcov.continuous hcov.isSeparatedMap
  -- the open part
  set Uo : Set (AffPt B) := {x | x h ≠ 0}
  obtain ⟨hψ, hψr⟩ := AffPt.isOpenEmbedding_restrictAway h
  let eψ : AffPt Bh ≃ₜ Uo := hψ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hψr)
  have heψ : ∀ y, (eψ y : AffPt B) = AffPt.restrictAway h y := fun y => rfl
  let EU : Type := fA ⁻¹' Uo
  let fU : EU → AffPt Bh := fun e => eψ.symm (Uo.restrictPreimage fA e)
  have hfU : ∀ e : EU, AffPt.restrictAway h (fU e) = fA e.1 := fun e => by
    rw [← heψ]; simp [fU, Set.restrictPreimage]
  have hcovU : IsCoveringMap fU := (hcov.restrictPreimage Uo).homeomorph_comp eψ.symm
  have hsurjU : Function.Surjective fU := by
    intro y
    obtain ⟨e, he⟩ := hsurj (eψ y)
    refine ⟨⟨e, by rw [Set.mem_preimage, he]; exact (eψ y).2⟩, ?_⟩
    apply eψ.injective
    simp only [fU, Homeomorph.apply_symm_apply]
    exact Subtype.ext he
  have hfinU : ∀ y, (fU ⁻¹' {y}).Finite := by
    intro y
    refine ((hfin (eψ y)).preimage Subtype.val_injective.injOn).subset fun e he => ?_
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at he ⊢
    rw [← he]
    simp [fU, Set.restrictPreimage]
  -- algebraization over the open part
  obtain ⟨CU, _, _, θU, hθf, hθe, eU, heU⟩ :=
    algebraization_of_riemannExistence Bh hRE EU fU hcovU hsurjU hfinU
  -- `E_U` is preconnected
  have hOd : Dense (fA ⁻¹' Uo) := (dense_ne_zero hh).preimage hcov.isOpenMap
  have hubE : ∀ e : E, fA e ∈ Uoᶜ → ∀ U ∈ 𝓝 e, ∃ V ∈ 𝓝 e, V ⊆ U ∧ IsPreconnected (V ∩ fA ⁻¹' Uo) := by
    intro e he
    have hz : fA e h = 0 := by simpa [Uo] using he
    exact unibranch_of_isLocalHomeomorph hcov.isLocalHomeomorph (hUB B h hh (fA e) hz)
  have hpcU : IsPreconnected (fA ⁻¹' Uo) := isPreconnected_of_unibranch hOd fun e he => hubE e he
  have : PreconnectedSpace EU := Subtype.preconnectedSpace hpcU
  have : PreconnectedSpace (AffPt CU) := eU.symm.surjective.denseRange.preconnectedSpace eU.symm.continuous
  -- `C_U` as a `B_h`-algebra; its unique minimal prime
  let _ : Algebra Bh CU := θU.toRingHom.toAlgebra
  have : IsScalarTower ℂ Bh CU := IsScalarTower.of_algebraMap_eq fun c => (θU.commutes c).symm
  have : Module.Finite Bh CU := hθf
  have : Algebra.Etale Bh CU := RingHom.etale_algebraMap.1 hθe
  let _ : Algebra B CU := ((algebraMap Bh CU).comp (algebraMap B Bh)).toAlgebra
  have : IsScalarTower B Bh CU := IsScalarTower.of_algebraMap_eq fun b => rfl
  have : IsScalarTower ℂ B CU := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap ℂ CU c = θU (algebraMap B Bh (algebraMap ℂ B c))
    rw [← IsScalarTower.algebraMap_apply ℂ B Bh, θU.commutes]
  have hsub := subsingleton_minimalPrimes (A := Bh) (S := CU)
  obtain ⟨e₀, he₀⟩ := hOd.nonempty
  have hnt : Nontrivial CU := by
    let u := eU.symm ⟨e₀, he₀⟩
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have := congrArg u h01
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  obtain ⟨⟨p, hp⟩⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal CU)) bot_ne_top
  have : p.IsPrime := hp.1.1
  have : Module.IsTorsionFree Bh CU := inferInstance
  let D := CU ⧸ p
  have hinjD : Function.Injective (algebraMap Bh D) := injective_algebraMap_quot_minimalPrime hp
  have : Module.Finite Bh D := inferInstance
  have : Algebra.FiniteType ℂ CU := Algebra.FiniteType.trans (S := Bh) inferInstance inferInstance
  -- points of `D` are the points of `C_U`
  have hker : ∀ u : AffPt CU, p ≤ RingHom.ker u := by
    intro u
    have : (RingHom.ker u).IsPrime := RingHom.ker_isPrime _
    obtain ⟨q, hq, hqk⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ RingHom.ker u)
    rw [hsub hp hq]; exact hqk
  let τf : AffPt D → AffPt CU := AffPt.comap (Ideal.Quotient.mkₐ ℂ p)
  have hτinj : Function.Injective τf := by
    intro y y' hyy
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (fun u : AffPt CU => u s) hyy
  have hτsurj : Function.Surjective τf := fun u =>
    ⟨Ideal.Quotient.liftₐ p u (fun s hs => hker u hs), AlgHom.ext fun s => rfl⟩
  have : T2Space (AffPt CU) := (locallyCompact_t2_affPt CU).1
  have : LocallyCompactSpace (AffPt CU) := (locallyCompact_t2_affPt CU).2
  have hτcl : IsClosedMap τf := isClosedMap_comap (φ := Ideal.Quotient.mkₐ ℂ p)
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  let τ : AffPt D ≃ₜ AffPt CU := (Equiv.ofBijective τf ⟨hτinj, hτsurj⟩).toHomeomorphOfContinuousClosed
    (AffPt.continuous_comap _) hτcl
  -- the normal model
  obtain ⟨C, _, _, _, _, _, _, _, _, ρ, hρc, hρcl, hρs, hρcomp, b₀, hb₀, hρinj⟩ :=
    exists_normal_model (B := B) (D := D) hh hinjD
  -- the identification over `{h ≠ 0}`
  let X : Type := {w : AffPt C // w (algebraMap B C h) ≠ 0}
  let κ : X → EU := fun w => eU (τ (ρ w))
  have hκc : Continuous κ := eU.continuous.comp (τ.continuous.comp hρc)
  have hκcl : IsClosedMap κ := eU.isClosedMap.comp (τ.isClosedMap.comp hρcl)
  have hκs : Function.Surjective κ := eU.surjective.comp (τ.surjective.comp hρs)
  have hκf : ∀ w : X, fA (κ w).1 = AffPt.comap (IsScalarTower.toAlgHom ℂ B C) w.1 := by
    intro w
    rw [← hfU, heU, ← hρcomp w]
    rfl
  have hwh : ∀ (z : AffPt B) (w : FibPt (C := C) z), w.1 (algebraMap B C h) = z h := fun z w =>
    congrArg (fun χ : AffPt B => χ h) w.2
  -- fibre maps
  let κz (z : AffPt B) (hz : z h ≠ 0) : FibPt (C := C) z → fA ⁻¹' {z} := fun w =>
    ⟨(κ ⟨w.1, by rw [hwh]; exact hz⟩).1, by
      change fA _ = z
      rw [hκf]; exact w.2⟩
  have hκzs : ∀ z (hz : z h ≠ 0), Function.Surjective (κz z hz) := by
    intro z hz e
    have heU' : fA e.1 ∈ Uo := by
      change fA e.1 h ≠ 0
      rw [show fA e.1 = z from e.2]; exact hz
    obtain ⟨w, hw⟩ := hκs ⟨e.1, heU'⟩
    have hwz : AffPt.comap (IsScalarTower.toAlgHom ℂ B C) w.1 = z := by
      rw [← hκf, hw]; exact e.2
    refine ⟨⟨w.1, hwz⟩, Subtype.ext ?_⟩
    change (κ ⟨w.1, _⟩).1 = e.1
    rw [show (⟨w.1, _⟩ : X) = w from rfl, hw]
  have hfinC : ∀ z : AffPt B, Finite (FibPt (C := C) z) := fun z => finite_fibPt z
  have hfinE : ∀ z : AffPt B, Finite (fA ⁻¹' {z}) := fun z => (hfin z).to_subtype
  have hEC : ∀ z (hz : z h ≠ 0), Nat.card (fA ⁻¹' {z}) ≤ Nat.card (FibPt (C := C) z) :=
    fun z hz => Nat.card_le_card_of_surjective _ (hκzs z hz)
  -- the generic point
  obtain ⟨rC, hrC, hgenC⟩ := exists_generic_card (A := B) (C := C)
  obtain ⟨z₀, hz₀⟩ := exists_ne_zero_point (mul_ne_zero (mul_ne_zero hrC hh) hb₀)
  rw [map_mul, map_mul] at hz₀
  have hz₀r : z₀ rC ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz₀)
  have hz₀h : z₀ h ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz₀)
  have hz₀b : z₀ b₀ ≠ 0 := right_ne_zero_of_mul hz₀
  have hκz₀ : Function.Injective (κz z₀ hz₀h) := by
    intro w w' hww'
    have h1 : κ ⟨w.1, by rw [hwh]; exact hz₀h⟩ = κ ⟨w'.1, by rw [hwh]; exact hz₀h⟩ := by
      have h0 := congrArg Subtype.val hww'
      exact Subtype.ext h0
    have h2 := τ.injective (eU.injective h1)
    have h3 := hρinj _ _ h2 (by
      change w.1 (algebraMap B C b₀) ≠ 0
      rw [show w.1 (algebraMap B C b₀) = z₀ b₀ from congrArg (fun χ : AffPt B => χ b₀) w.2]
      exact hz₀b)
    exact Subtype.ext (Subtype.mk.inj h3)
  set dC := Module.finrank (FractionRing B) (FractionRing C)
  have hk : ∀ z : AffPt B, Nat.card (fA ⁻¹' {z}) = dC := by
    intro z
    rw [natCard_fibre_eq hcov z z₀]
    refine le_antisymm ?_ ?_
    · rw [← hgenC z₀ hz₀r]; exact hEC z₀ hz₀h
    · rw [← hgenC z₀ hz₀r]; exact Nat.card_le_card_of_injective _ hκz₀
  -- `κ` is a homeomorphism
  have hκinj : Function.Injective κ := by
    intro w w' hww'
    set z := AffPt.comap (IsScalarTower.toAlgHom ℂ B C) w.1
    have hz' : AffPt.comap (IsScalarTower.toAlgHom ℂ B C) w'.1 = z := by
      rw [← hκf, ← hww', hκf]
    have hzh : z h ≠ 0 := w.2
    have hbij := (hκzs z hzh).bijective_of_nat_card_le (by
      rw [hk z]; exact card_fibPt_le_finrank z)
    have hval : (κ w).1 = (κ w').1 := congrArg Subtype.val hww'
    have := hbij.1 (a₁ := ⟨w.1, rfl⟩) (a₂ := ⟨w'.1, hz'⟩) (Subtype.ext hval)
    exact Subtype.ext (Subtype.mk.inj this)
  let κh : X ≃ₜ EU := (Equiv.ofBijective κ ⟨hκinj, hκs⟩).toHomeomorphOfContinuousClosed hκc hκcl
  have hκh : ∀ x, κh x = κ x := fun x => rfl
  -- the global comparison
  have : Algebra.FiniteType ℂ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : T2Space (AffPt C) := (locallyCompact_t2_affPt C).1
  have : LocallyCompactSpace (AffPt C) := (locallyCompact_t2_affPt C).2
  have hπP : IsProperMap fA := hcov.isProperMap_of_finite hfin
  have : WeaklyLocallyCompactSpace E := weaklyLocallyCompactSpace_of_isProperMap hπP
  have : RegularSpace E := inferInstance
  have : RegularSpace (AffPt C) := inferInstance
  have hBC : Module.Finite B C := inferInstance
  have hfinθ : (IsScalarTower.toAlgHom ℂ B C).toRingHom.Finite := RingHom.finite_algebraMap.2 hBC
  have hπQ : IsProperMap (AffPt.comap (IsScalarTower.toAlgHom ℂ B C)) := isProperMap_comap hfinθ
  have hhC : algebraMap B C h ≠ 0 := fun h0 =>
    hh (FaithfulSMul.algebraMap_injective B C (h0.trans (map_zero _).symm))
  have hXo : IsOpen {w : AffPt C | w (algebraMap B C h) ≠ 0} := AffPt.isOpen_ne_zero _
  have hUo : IsOpen (fA ⁻¹' Uo) := (AffPt.isOpen_ne_zero h).preimage hcov.continuous
  let ιQ : EU → AffPt C := fun e => (κh.symm e).1
  have hιQ : IsOpenEmbedding ιQ := hXo.isOpenEmbedding_subtypeVal.comp κh.symm.isOpenEmbedding
  have hrQ : Set.range ιQ = AffPt.comap (IsScalarTower.toAlgHom ℂ B C) ⁻¹' Uoᶜᶜ := by
    rw [compl_compl]
    ext w
    constructor
    · rintro ⟨e, rfl⟩; exact (κh.symm e).2
    · intro hw
      exact ⟨κh ⟨w, hw⟩, by simp [ιQ]⟩
  have hcomm : ∀ e : EU, fA e.1 = AffPt.comap (IsScalarTower.toAlgHom ℂ B C) (ιQ e) := by
    intro e
    have := hκf (κh.symm e)
    rw [← hκh, Homeomorph.apply_symm_apply] at this
    exact this
  obtain ⟨Φ, -, hΦ⟩ := exists_homeomorph_of_unibranch (Y := AffPt B) (B := Uoᶜ) (πP := fA)
    (πQ := AffPt.comap (IsScalarTower.toAlgHom ℂ B C)) (ιP := (Subtype.val : EU → E)) (ιQ := ιQ)
    hπP hπQ hUo.isOpenEmbedding_subtypeVal hιQ (by rw [Subtype.range_coe, compl_compl]) hrQ
    (by rw [Subtype.range_coe]; exact hOd)
    (by rw [hrQ, compl_compl]; exact dense_ne_zero hhC)
    hcomm (fun b _ => hfin b) (fun b _ => finite_fibre hfinθ b)
    (fun x hx => by rw [Subtype.range_coe]; exact hubE x hx)
    (fun w hw => by
      rw [hrQ, compl_compl]
      have hw0 : w (algebraMap B C h) = 0 := by simpa [Uo] using hw
      exact hUB C (algebraMap B C h) hhC w hw0)
  -- étaleness
  have hcard : ∀ z : AffPt B, Nat.card (FibPt (C := C) z) = Nat.card (fA ⁻¹' {z}) := by
    intro z
    refine Nat.card_congr
      { toFun := fun w => ⟨Φ.symm w.1, by
          change fA _ = z
          rw [← hΦ, Homeomorph.apply_symm_apply]; exact w.2⟩
        invFun := fun e => ⟨Φ e.1, by rw [hΦ]; exact e.2⟩
        left_inv := fun w => Subtype.ext (Φ.apply_symm_apply w.1)
        right_inv := fun e => Subtype.ext (Φ.symm_apply_apply e.1) }
  have het : Algebra.Etale B C := etale_of_finrank_le_card fun z => by rw [hcard, hk]
  refine ⟨C, inferInstance, inferInstance, IsScalarTower.toAlgHom ℂ B C, hfinθ,
    RingHom.etale_algebraMap.2 het, Φ.symm, fun w => ?_⟩
  rw [← hΦ, Homeomorph.apply_symm_apply]

end Artin

end StableAdams.EtaleHomotopyType
