module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import StableAdams.AlgebraicGeometry.Morphisms.Etale.OverField
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connected etale schemes over an algebraically closed field
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories


theorem connected_coproduct_unique_index (U : Scheme.{u}) [ConnectedSpace U]
    {I : Type u} (X : I → Scheme.{u}) (hX : ∀ i, Nonempty (X i))
    (e : U ≅ ∐ X) : Nonempty (Unique I) := by
  let h : U ≃ₜ (Σ i, X i) := e.hom.homeomorph.trans (sigmaMk X).symm
  have hI : Nonempty I := by
    obtain ⟨u⟩ := (inferInstance : Nonempty U)
    exact ⟨(h u).1⟩
  obtain ⟨i₀, t, -, ht⟩ :=
    Sigma.isPreconnected_iff.mp (isPreconnected_range h.continuous)
  have key : ∀ j : I, j = i₀ := by
    intro j
    obtain ⟨x⟩ := hX j
    obtain ⟨u, hu⟩ := h.surjective ⟨j, x⟩
    have hmem : (⟨j, x⟩ : Σ i, X i) ∈ Set.range h := ⟨u, hu⟩
    rw [ht] at hmem
    obtain ⟨y, -, hy⟩ := hmem
    exact (congrArg Sigma.fst hy).symm
  exact ⟨⟨⟨i₀⟩, key⟩⟩


theorem isIso_Spec_algebraMap_of_finite (k K : Type u) [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] [Module.Finite k K] :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  have hb : Function.Bijective (algebraMap k K) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  have : IsIso (CommRingCat.ofHom (algebraMap k K)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hb
  infer_instance


theorem isIso_of_etale_of_connected (k : Type u) [Field k] [IsAlgClosed k] (U : Scheme.{u})
    [ConnectedSpace U] (f : U ⟶ Spec (.of k)) [Etale f] : IsIso f := by
  obtain ⟨I, K, _, _, hK, e, he⟩ := (etale_iff_decomposition k U f).mp ‹_›
  obtain ⟨hI⟩ := connected_coproduct_unique_index U (fun i => Spec (.of (K i)))
    (fun i => inferInstance) e
  have : IsIso (Sigma.ι (fun i => Spec (.of (K i))) default) := by
    rw [← coproductUniqueIso_inv]; infer_instance
  have : IsIso (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) := by
    have h1 := (hK default).1
    have := isIso_Spec_algebraMap_of_finite k (K default)
    have hfac : Sigma.ι (fun i => Spec (.of (K i))) default ≫
        (Sigma.desc fun i => Spec.map (CommRingCat.ofHom (algebraMap k (K i)))) =
        Spec.map (CommRingCat.ofHom (algebraMap k (K default))) := Sigma.ι_desc _ _
    exact IsIso.of_isIso_fac_left hfac
  rw [← he]
  infer_instance

end StableAdams.AlgebraicPermutativeCategories
