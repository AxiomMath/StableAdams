module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Etale schemes over a field
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

lemma locallyQuasiFinite_of_etale {X Y : Scheme.{u}} (f : X ⟶ Y) [Etale f] :
    LocallyQuasiFinite f := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h := HasRingHomProperty.appLE @Etale f ‹_› U V e
  algebraize [(f.appLE U V e).hom]
  show @Algebra.QuasiFinite _ _ _ _ (f.appLE U V e).hom.toAlgebra
  infer_instance

lemma discreteTopology_of_etale_field {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Etale f] : DiscreteTopology X := by
  have := locallyQuasiFinite_of_etale f
  have h := f.isDiscrete_preimage_singleton default
  have : f ⁻¹' {default} = Set.univ := by
    ext x; simp [Subsingleton.elim (f x) default]
  rw [this, isDiscrete_univ_iff] at h
  exact h


/-- The decomposition asserted in `etale-over-field-decomposition`. -/
def EtaleOverFieldDecomposition (k : Type u) [Field k] (U : Scheme.{u})
    (f : U ⟶ Spec (.of k)) : Prop :=
  ∃ (I : Type u) (K : I → Type u) (_ : ∀ i, Field (K i)) (_ : ∀ i, Algebra k (K i)),
    (∀ i, Module.Finite k (K i) ∧ Algebra.IsSeparable k (K i)) ∧
    ∃ e : U ≅ ∐ (fun i => Spec (.of (K i))),
      e.hom ≫ Sigma.desc (fun i => Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) = f

lemma etale_SpecMap_of_finite_separable (k K : Type u) [Field k] [Field K] [Algebra k K]
    [Module.Finite k K] [Algebra.IsSeparable k K] :
    Etale (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap k K).Etale
  rw [RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale k K := .of_isSeparable k K
  have : Algebra.FinitePresentation k K := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

section decomposition

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The single-point open at a point of a discrete scheme. -/
def pointOpen [DiscreteTopology X] (x : X) : X.Opens := ⟨{x}, isOpen_discrete _⟩

lemma isAffineOpen_pointOpen [DiscreteTopology X] (x : X) : IsAffineOpen (pointOpen x) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_singleton x) (pointOpen x).2
  have : V = pointOpen x := by
    apply TopologicalSpace.Opens.ext
    refine le_antisymm hVU ?_
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hxV
  exact this ▸ hV

/-- The coefficient map of the point chart. -/
noncomputable def pointCoeff [DiscreteTopology X] (x : X) :
    CommRingCat.of k ⟶ Γ(X, pointOpen x) :=
  (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (pointOpen x) le_top

lemma SpecMap_pointCoeff [DiscreteTopology X] (x : X) :
    Spec.map (pointCoeff f x) = (isAffineOpen_pointOpen x).fromSpec ≫ f := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) (isAffineOpen_pointOpen x),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

lemma etale_pointCoeff [Etale f] [DiscreteTopology X] (x : X) : (pointCoeff f x).hom.Etale := by
  have h := HasRingHomProperty.appLE @Etale f ‹_› ⟨⊤, isAffineOpen_top _⟩
    ⟨pointOpen x, isAffineOpen_pointOpen x⟩ le_top
  exact (RingHom.Etale.respectsIso.cancel_left_isIso _ _).mpr h

lemma isField_pointOpen [Etale f] [DiscreteTopology X] (x : X) : IsField Γ(X, pointOpen x) := by
  let := (pointCoeff f x).hom.toAlgebra
  have : Algebra.Etale k Γ(X, pointOpen x) := etale_pointCoeff f x
  have hred := Algebra.FormallyUnramified.isReduced_of_field k Γ(X, pointOpen x)
  have hU := isAffineOpen_pointOpen (X := X) x
  -- the prime spectrum is a single point
  have hsub : Subsingleton (PrimeSpectrum Γ(X, pointOpen x)) := by
    constructor
    intro p q
    have hinj := hU.isoSpec.inv.homeomorph.injective
    apply hinj
    exact Subtype.ext ((Set.mem_singleton_iff.mp (Subtype.prop _)).trans
      (Set.mem_singleton_iff.mp (Subtype.prop _)).symm)
  have hne : Nonempty (PrimeSpectrum Γ(X, pointOpen x)) :=
    ⟨hU.isoSpec.hom ⟨x, rfl⟩⟩
  have : Nontrivial Γ(X, pointOpen x) := PrimeSpectrum.nonempty_iff_nontrivial.mp hne
  rw [Ring.isField_iff_maximal_bot]
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, pointOpen x)
  have hbot : (⊥ : Ideal Γ(X, pointOpen x)) = m := by
    have h1 : nilradical Γ(X, pointOpen x) = ⊥ := nilradical_eq_zero _
    rw [← h1, nilradical_eq_sInf]
    apply le_antisymm (sInf_le hm.isPrime)
    refine le_sInf fun J hJ => ?_
    have : (⟨J, hJ⟩ : PrimeSpectrum _) = ⟨m, hm.isPrime⟩ := Subsingleton.elim _ _
    rw [show J = m from congrArg PrimeSpectrum.asIdeal this]
  rw [hbot]; exact hm

end decomposition

section decomposition'

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The comparison map from the coproduct of point charts. -/
noncomputable def pointChartsDesc [DiscreteTopology X] :
    ∐ (fun x : X => Spec Γ(X, pointOpen x)) ⟶ X :=
  Sigma.desc fun x => (isAffineOpen_pointOpen x).fromSpec

instance [DiscreteTopology X] : IsIso (pointChartsDesc (X := X)) := by
  have hoi : IsOpenImmersion (pointChartsDesc (X := X)) := by
    have : ∀ x : X, IsOpenImmersion (isAffineOpen_pointOpen x).fromSpec :=
      fun x => (isAffineOpen_pointOpen x).isOpenImmersion_fromSpec
    refine isOpenImmersion_sigmaDesc _ _ ?_
    intro x y hxy
    simp only [Function.onFun, IsAffineOpen.range_fromSpec]
    exact Set.disjoint_singleton.mpr hxy
  refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨hoi, ⟨fun y => ?_⟩⟩
  have hy : y ∈ Set.range (isAffineOpen_pointOpen y).fromSpec := by
    rw [IsAffineOpen.range_fromSpec]; rfl
  obtain ⟨a, ha⟩ := hy
  refine ⟨Sigma.ι (fun x : X => Spec Γ(X, pointOpen x)) y a, ?_⟩
  rw [← Scheme.Hom.comp_apply, pointChartsDesc, Sigma.ι_desc, ha]

end decomposition'


theorem etale_iff_decomposition (k : Type u) [Field k] (U : Scheme.{u})
    (f : U ⟶ Spec (.of k)) : Etale f ↔ EtaleOverFieldDecomposition k U f := by
  constructor
  · intro hf
    have hd := discreteTopology_of_etale_field f
    let hF : ∀ x : U, Field Γ(U, pointOpen x) := fun x => (isField_pointOpen f x).toField
    let hA : ∀ x : U, Algebra k Γ(U, pointOpen x) := fun x => (pointCoeff f x).hom.toAlgebra
    refine ⟨U, fun x => Γ(U, pointOpen x), hF, hA, fun x => ?_, ?_⟩
    · have : Algebra.Etale k Γ(U, pointOpen x) := etale_pointCoeff f x
      have : Module.Free k Γ(U, pointOpen x) := Module.Free.of_divisionRing _ _
      exact ⟨Algebra.FormallyUnramified.finite_of_free _ _,
        (Algebra.FormallyEtale.iff_isSeparable k _).mp inferInstance⟩
    · refine ⟨(asIso (pointChartsDesc (X := U))).symm, ?_⟩
      rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
      refine Sigma.hom_ext _ _ fun x => ?_
      rw [Sigma.ι_desc, pointChartsDesc, Sigma.ι_desc_assoc, ← SpecMap_pointCoeff]
      rfl
  · rintro ⟨I, K, _, _, hK, e, he⟩
    rw [← he]
    have : Etale (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) := by
      have : IsZariskiLocalAtSource @Etale.{u} :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
      refine IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun i => ?_
      have := (hK i).1
      have := (hK i).2
      exact etale_SpecMap_of_finite_separable k (K i)
    infer_instance
end StableAdams.AlgebraicPermutativeCategories
