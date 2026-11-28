module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ArbitraryCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Algebraization
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.OfCoverModel
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cover models from connected cover models

* `coverModel_of_conn`: if every preconnected nonempty finite covering of `AffPt B` has a finite étale
  model, so does every nonempty one (product over the finitely many components). This is
  `coverModel_normal` with the connected case as a premise.
* `riemannExistenceAffine_of_conn`: hence `RiemannExistenceAffine (specOver B)`.
-/

noncomputable section

open Set Topology Filter StableAdams.AlgebraicPermutativeCategories CategoryTheory AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace Artin

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **Algebraizations of arbitrary nonempty coverings from those of connected ones.** -/
theorem coverModel_of_conn (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (hconn : ∀ (E' : Type) [TopologicalSpace E'] [PreconnectedSpace E'] [Nonempty E']
      (fA' : E' → AffPt B), IsCoveringMap fA' → (∀ z, (fA' ⁻¹' {z}).Finite) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : B →ₐ[ℂ] C),
        θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧
          ∃ eC : AffPt C ≃ₜ E', ∀ w, fA' (eC w) = AffPt.comap θ w)
    (E : Type) [TopologicalSpace E] (fA : E → AffPt B) (hcov : IsCoveringMap fA)
    (hfin : ∀ z, (fA ⁻¹' {z}).Finite) (hne : Nonempty E) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : B →ₐ[ℂ] C),
      θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧ ∃ eC : AffPt C ≃ₜ E, ∀ w, fA (eC w) = AffPt.comap θ w := by
  classical
  have : PreconnectedSpace (AffPt B) := preconnectedSpace_affPt B
  have : T2Space E := t2Space_of_isSeparatedMap hcov.continuous hcov.isSeparatedMap
  have : StronglyLocallyContractibleSpace (AffPt B) := StableAdams.ConnectiveComplexKTheory.SingularLocal.slc_AffPt B
  have : StronglyLocallyContractibleSpace E := IsLocalHomeomorph.stronglyLocallyContractibleSpace hcov.isLocalHomeomorph
  -- the connected components
  let ι := ConnectedComponents E
  let S : ι → Set E := fun c => {x | (x : ConnectedComponents E) = c}
  have hSeq : ∀ x : E, S x = connectedComponent x := fun x => by
    ext y; exact ConnectedComponents.coe_eq_coe'
  have hSclopen : ∀ c, IsClopen (S c) := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hSeq]; exact isClopen_connectedComponent
  have hScov : ∀ c, IsCoveringMap (fun x : S c => fA x) ∧ ∀ y, ((fun x : S c => fA x) ⁻¹' {y}).Finite :=
    fun c => isCoveringMap_restrict_isClopen hcov hfin (hSclopen c)
  have hSne : ∀ c, Nonempty (S c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨⟨x, rfl⟩⟩
  have hSpc : ∀ c, PreconnectedSpace (S c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [hSeq]
    exact Subtype.preconnectedSpace isPreconnected_connectedComponent
  -- finitely many components
  obtain ⟨e₀⟩ := hne
  have hsurjS : ∀ c, Function.Surjective (fun x : S c => fA x) := fun c =>
    have := hSne c
    surjective_of_isCoveringMap (hScov c).1 (hScov c).2
  choose pt hpt using fun c => hsurjS c (fA e₀)
  have : Finite ι := by
    have : Finite (fA ⁻¹' {fA e₀}) := (hfin _).to_subtype
    refine Finite.of_injective (fun c => (⟨(pt c).1, hpt c⟩ : fA ⁻¹' {fA e₀})) fun c c' hcc => ?_
    have h1 := (pt c).2
    have h2 := (pt c').2
    have : ((pt c).1 : E) = (pt c').1 := congrArg Subtype.val hcc
    change ((pt c).1 : ConnectedComponents E) = c at h1
    change ((pt c').1 : ConnectedComponents E) = c' at h2
    rw [← h1, ← h2, this]
  have : Fintype ι := Fintype.ofFinite ι
  -- algebraize each component
  choose C instR instA θ hθf hθe eC heC using fun c : ι =>
    have := hSpc c
    have := hSne c
    hconn (S c) (fun x : S c => fA x) (hScov c).1 (hScov c).2
  -- the product
  let CP := ∀ c, C c
  let θP : B →ₐ[ℂ] CP := AlgHom.pi θ
  obtain ⟨ePi, hePi⟩ := affPtPiHomeo C
  let eS : (Σ c, S c) ≃ₜ E :=
    (Equiv.ofBijective (fun p : Σ c, S c => (p.2 : E)) ⟨by
        rintro ⟨c, x⟩ ⟨c', x'⟩ hxx
        have hx : (x.1 : E) = x'.1 := hxx
        have hc : c = c' := by rw [← x.2, ← x'.2, hx]
        subst hc
        congr 1
        exact Subtype.ext hx, fun x => ⟨⟨(x : ConnectedComponents E), x, rfl⟩, rfl⟩⟩).toHomeomorphOfContinuousOpen
      (continuous_sigma fun c => continuous_subtype_val)
      (isOpenMap_sigma.2 fun c => (hSclopen c).isOpen.isOpenMap_subtype_val)
  let e : AffPt CP ≃ₜ E := ePi.symm.trans ((sigmaHomeo eC).trans eS)
  let _ : ∀ c, Algebra B (C c) := fun c => (θ c).toRingHom.toAlgebra
  have : ∀ c, Module.Finite B (C c) := hθf
  have : ∀ c, Algebra.Etale B (C c) := fun c => RingHom.etale_algebraMap.1 (hθe c)
  have hPi : (θP : B →+* CP) = algebraMap B CP := by ext b c; rfl
  refine ⟨CP, inferInstance, inferInstance, θP, ?_, ?_, e, fun w => ?_⟩
  · change (θP : B →+* CP).Finite
    rw [hPi]; exact RingHom.finite_algebraMap.2 inferInstance
  · change (θP : B →+* CP).Etale
    rw [hPi]; exact RingHom.etale_algebraMap.2 inferInstance
  · obtain ⟨⟨c, χ⟩, rfl⟩ := ePi.surjective w
    have h1 : e (ePi ⟨c, χ⟩) = (eC c χ).1 := by
      change eS ((sigmaHomeo eC) (ePi.symm (ePi ⟨c, χ⟩))) = _
      rw [Homeomorph.symm_apply_apply]; rfl
    rw [h1, heC c χ, hePi]
    rfl


set_option synthInstance.maxHeartbeats 400000 in
/-- **Riemann existence from connected cover models.** -/
theorem riemannExistenceAffine_of_conn (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    (hconn : ∀ (E' : Type) [TopologicalSpace E'] [PreconnectedSpace E'] [Nonempty E']
      (fA' : E' → AffPt B), IsCoveringMap fA' → (∀ z, (fA' ⁻¹' {z}).Finite) →
      ∃ (C : Type) (_ : CommRing C) (_ : Algebra ℂ C) (θ : B →ₐ[ℂ] C),
        θ.toRingHom.Finite ∧ θ.toRingHom.Etale ∧
          ∃ eC : AffPt C ≃ₜ E', ∀ w, fA' (eC w) = AffPt.comap θ w) :
    RiemannExistenceAffine (specOver B) :=
  riemannExistenceAffine_of_coverModel B fun E _ fA hcov hfin hne =>
    coverModel_of_conn B hconn E fA hcov hfin hne

end Artin

end StableAdams.EtaleHomotopyType
