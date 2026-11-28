module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentPointsSpec
public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import StableAdams.Topology.Covering.Proper
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.ConnectedCovering
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.Algebraization
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.FiniteEtaleAscent
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NormalDomain
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extension of algebraizations: arbitrary coverings

* `affPtPiHomeo`: `Σ i, AffPt (C i) ≃ₜ AffPt (Π i, C i)` for a finite family. Each factor is the
  localization away from its idempotent (`isLocalization_away_eval`).
* `isCoveringMap_restrict_isClopen`: a finite covering restricts to a covering on clopen subsets.
* **`coverModel_normal`**: under the hypotheses of `coverModel_connected`, every nonempty finite
  covering of `AffPt B` is, compatibly, `AffPt C → AffPt B` for a finite étale `B`-algebra `C`. Its
  connected components are finitely many clopen coverings, because `AffPt B` is locally path
  connected (Matrix `slc_AffPt`). `C` is the product of the algebraizations of the components.
* **`riemannExistenceAffine_specOver_of_basicOpen`**: let `B` be an integrally closed domain of finite
  type over `ℂ` and `h ≠ 0`. Then `RiemannExistenceAffine (specOver B[1/h])` implies
  `RiemannExistenceAffine (specOver B)`, under the premise `NormalUnibranch`.
-/

noncomputable section

open Set Topology Filter StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Points of a finite product of algebras.** -/
theorem affPtPiHomeo {ι : Type} [Fintype ι] [DecidableEq ι] (C : ι → Type) [∀ i, CommRing (C i)]
    [∀ i, Algebra ℂ (C i)] :
    ∃ e : (Σ i, AffPt (C i)) ≃ₜ AffPt (∀ i, C i),
      ∀ i (χ : AffPt (C i)), e ⟨i, χ⟩ = AffPt.comap (Pi.evalAlgHom ℂ C i) χ := by
  classical
  let g : (Σ i, AffPt (C i)) → AffPt (∀ i, C i) := fun p => AffPt.comap (Pi.evalAlgHom ℂ C p.1) p.2
  have hemb : ∀ i, IsOpenEmbedding (AffPt.comap (Pi.evalAlgHom ℂ C i)) := by
    intro i
    let _ := evalAlg C i
    have : IsScalarTower ℂ (∀ j, C j) (C i) := IsScalarTower.of_algebraMap_eq fun c => rfl
    have : IsLocalization.Away (Pi.single i 1 : ∀ j, C j) (C i) := isLocalization_away_eval C i
    have h := (isOpenEmbedding_comap_away (R := ∀ j, C j) (R' := C i) (Pi.single i 1)).1
    exact h
  have hinj : Function.Injective g := by
    rintro ⟨i, χ⟩ ⟨j, χ'⟩ h
    have hij : i = j := by
      by_contra hij
      have := congrArg (fun ψ : AffPt (∀ k, C k) => ψ (Pi.single i 1)) h
      simp only [g, AffPt.comap, AlgHom.coe_comp, Function.comp_apply, Pi.evalAlgHom_apply,
        Pi.single_eq_same, map_one, Pi.single_eq_of_ne' hij, map_zero] at this
      exact one_ne_zero this
    subst hij
    congr 1
    ext c
    have := congrArg (fun ψ : AffPt (∀ k, C k) => ψ (Pi.single i c)) h
    simpa [g, AffPt.comap] using this
  have hsurj : Function.Surjective g := by
    intro ψ
    have hsum : ∑ i, ψ (Pi.single i 1) = 1 := by
      rw [← map_sum, Finset.univ_sum_single]
      exact map_one ψ
    obtain ⟨i, -, hi0⟩ : ∃ i ∈ Finset.univ, ψ (Pi.single i 1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hsum
      exact zero_ne_one hsum
    have hi1 : ψ (Pi.single i 1) = 1 := by
      have hsq : ψ (Pi.single i 1) * ψ (Pi.single i 1) = ψ (Pi.single i 1) := by
        rw [← map_mul, ← Pi.single_mul, mul_one]
      have := mul_left_cancel₀ hi0 (hsq.trans (mul_one _).symm)
      exact this
    have hsingle : ∀ x : ∀ j, C j, (Pi.single i (x i) : ∀ j, C j) = x * Pi.single i 1 := by
      intro x; ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    let χ : AffPt (C i) :=
      { toFun := fun c => ψ (Pi.single i c)
        map_one' := hi1
        map_mul' := fun c d => by rw [Pi.single_mul, map_mul]
        map_zero' := by rw [Pi.single_zero, map_zero]
        map_add' := fun c d => by rw [Pi.single_add, map_add]
        commutes' := fun r => by
          have : (Pi.single i (algebraMap ℂ (C i) r) : ∀ j, C j) =
              algebraMap ℂ (∀ j, C j) r * Pi.single i 1 := by
            ext j
            by_cases hj : j = i
            · subst hj; simp [Algebra.algebraMap_eq_smul_one]
            · simp [Pi.single_eq_of_ne hj]
          change ψ _ = r
          rw [this, map_mul, AlgHom.commutes, hi1, mul_one, Algebra.algebraMap_self_apply] }
    refine ⟨⟨i, χ⟩, ?_⟩
    ext x
    change ψ (Pi.single i (x i)) = ψ x
    rw [hsingle, map_mul, hi1, mul_one]
  have hcont : Continuous g := continuous_sigma fun i => AffPt.continuous_comap (Pi.evalAlgHom ℂ C i)
  have hopen : IsOpenMap g := isOpenMap_sigma.2 fun i => (hemb i).isOpenMap
  exact ⟨(Equiv.ofBijective g ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hcont hopen,
    fun i χ => rfl⟩

/-- Fibrewise homeomorphisms of sigma types. -/
def sigmaHomeo {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (F : ∀ i, X i ≃ₜ Y i) : (Σ i, X i) ≃ₜ Σ i, Y i where
  toEquiv := Equiv.sigmaCongrRight fun i => (F i).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (F i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (F i).symm.continuous

/-- **Finite coverings restrict to coverings on clopen subsets.** -/
theorem isCoveringMap_restrict_isClopen {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]
    [T2Space E] {f : E → Y} (hf : IsCoveringMap f) (hfin : ∀ y, (f ⁻¹' {y}).Finite) {S : Set E}
    (hS : IsClopen S) :
    IsCoveringMap (fun x : S => f x) ∧ ∀ y, ((fun x : S => f x) ⁻¹' {y}).Finite := by
  have hfin' : ∀ y, ((fun x : S => f x) ⁻¹' {y}).Finite := fun y =>
    Set.Finite.preimage (f := (Subtype.val : S → E)) Subtype.val_injective.injOn (hfin y)
  refine ⟨?_, hfin'⟩
  have hcl : IsClosedMap (fun x : S => f x) :=
    (hf.isClosedMap_of_finite hfin).comp hS.isClosed.isClosedMap_subtype_val
  have hlh : IsLocalHomeomorph (fun x : S => f x) :=
    hf.isLocalHomeomorph.comp hS.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact hcl.isCoveringMapOn_of_isLocalHomeomorphOn (fun y _ => hfin' y) hlh.isLocalHomeomorphOn

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3200000 in
/-- **Extension of algebraizations for arbitrary nonempty coverings.** -/
theorem coverModel_normal (hUB : NormalUnibranch) (B : Type) [CommRing B] [IsDomain B]
    [Algebra ℂ B] [IsIntegrallyClosed B] [Algebra.FiniteType ℂ B] {h : B} (hh : h ≠ 0)
    (hRE : RiemannExistenceAffine (specOver (Localization.Away h)))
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
    coverModel_connected hUB B hh hRE (S c) (fun x : S c => fA x) (hScov c).1 (hScov c).2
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

end Artin

end StableAdams.EtaleHomotopyType
