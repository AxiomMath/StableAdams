module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
public import StableAdams.RingTheory.Henselian.StrictHenselization.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Unramified.LocalStructure
import StableAdams.RingTheory.Etale.IndEtale.FilteredColimit
import StableAdams.RingTheory.Henselian.StrictHenselization.UniversalProperty
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of the factors to a normal base

Let `A' → A` be surjective and `D` a henselian local `A`-algebra, ind-étale over `A` (colimit
form), regarded as an `A'`-algebra.  Let `k` be its residue field and `h : Sh A' k → D` an
`A'`-algebra map over `k` (e.g. the one given by the universal property `existsUnique_lift` with
the residue map as point).

* `range_subset_of_pair`: every `A`-algebra map from a standard étale `A`-algebra to `D` has image
  in the image of `h`.  The pair `(f, g)` is lifted to `(f', g' f'')` over `A'`, whose ring maps
  onto the given one; the two `A'`-maps to `D` agree by uniqueness of stage lifts.
* `range_subset_of_etale`: the same for étale `A`-algebras (localize at a standard étale
  neighbourhood of the point).
* **`surjective_of_lift`**: `h` is surjective.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.StrictHenselization
open scoped TensorProduct

universe u

variable {A A' : Type u} [CommRing A] [CommRing A'] [Algebra A' A]
  (hσ : Function.Surjective (algebraMap A' A))
  {D : Type u} [CommRing D] [HenselianLocalRing D] [Algebra A D] [Algebra A' D]
  [IsScalarTower A' A D]
  (h : Sh A' (ResidueField D) →ₐ[A'] D) (hh : ∀ x, residue D (h x) = Φ x)

/-- The stage maps as `A'`-algebra maps. -/
noncomputable def toShAlg {R Ω : Type u} [CommRing R] [Field Ω] [Algebra R Ω] (N : PtNbhd R Ω) :
    N.P.Ring →ₐ[R] Sh R Ω :=
  { toSh N with commutes' := fun a => (algebraMap_eq N a).symm }

include hσ hh in
/-- **Images of standard étale `A`-algebras lie in the image of `h`.** -/
theorem range_subset_of_pair (P : StandardEtalePair A) (ν : P.Ring →ₐ[A] D) :
    Set.range ν ⊆ Set.range h := by
  classical
  letI : Algebra A' P.Ring := ((algebraMap A P.Ring).comp (algebraMap A' A)).toAlgebra
  haveI : IsScalarTower A' A P.Ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨f', hf'map, -, hf'm⟩ := lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts _ |>.2 (Polynomial.map_surjective _ hσ P.f)) P.monic_f
  obtain ⟨g₀, hg₀⟩ := Polynomial.map_surjective _ hσ P.g
  let P' : StandardEtalePair A' := ⟨f', hf'm, g₀ * derivative f', ⟨g₀, 0, 1, by ring⟩⟩
  have hev : ∀ q : A'[X], aeval P.X q = aeval P.X (q.map (algebraMap A' A)) := fun q =>
    (aeval_map_algebraMap A P.X q).symm
  have hXf : aeval P.X P.f = 0 := StandardEtalePair.hasMap_X.1
  have hXg : IsUnit (aeval P.X P.g) := StandardEtalePair.hasMap_X.2
  have hXd : IsUnit (aeval P.X (derivative P.f)) :=
    StandardEtalePair.hasMap_X.isUnit_derivative_f
  have hmap : P'.HasMap P.X := by
    refine ⟨?_, ?_⟩
    · change aeval P.X f' = 0
      rw [hev, hf'map]; exact hXf
    · change IsUnit (aeval P.X (g₀ * derivative f'))
      rw [map_mul, hev g₀, hg₀, hev (derivative f'), ← derivative_map, hf'map]
      exact hXg.mul hXd
  let u : P'.Ring →ₐ[A'] P.Ring := P'.lift P.X hmap
  have hX : u P'.X = P.X := P'.lift_X P.X hmap
  -- `u` is surjective
  have hu : Function.Surjective u := by
    have hv : IsUnit (aeval P'.X P'.g) := StandardEtalePair.hasMap_X.2
    let y : P'.Ring := aeval P'.X (derivative f') * ↑hv.unit⁻¹
    have hy : u y * aeval P.X P.g = 1 := by
      have h1 : u (aeval P'.X P'.g) = aeval P.X (g₀ * derivative f') := by
        rw [← aeval_algHom_apply, hX]
      have h2 : u (aeval P'.X (derivative f')) = aeval P.X (derivative f') := by
        rw [← aeval_algHom_apply, hX]
      have h3 : aeval P.X g₀ = aeval P.X P.g := by rw [hev, hg₀]
      have h4 : u ↑hv.unit⁻¹ * u (aeval P'.X P'.g) = 1 := by
        rw [← map_mul, hv.val_inv_mul, map_one]
      calc u y * aeval P.X P.g
          = u ↑hv.unit⁻¹ * (aeval P.X g₀ * aeval P.X (derivative f')) := by
            simp only [y, map_mul, h2, h3]; ring
        _ = 1 := by rw [← map_mul, ← h1, h4]
    let S : Subalgebra A P.Ring :=
      { u.range.toSubsemiring with
        algebraMap_mem' := fun a => by
          obtain ⟨a', rfl⟩ := hσ a
          exact ⟨algebraMap A' _ a', u.commutes a'⟩ }
    have hXS : P.X ∈ S := ⟨P'.X, hX⟩
    have hyS : u y ∈ S := ⟨y, rfl⟩
    have hval : ∀ q : A[X], (aeval (⟨P.X, hXS⟩ : S) q : P.Ring) = aeval P.X q := fun q =>
      (aeval_algHom_apply S.val _ q).symm
    have hS : P.HasMap (⟨P.X, hXS⟩ : S) := by
      refine ⟨Subtype.val_injective (by rw [hval]; exact hXf), ?_⟩
      refine IsUnit.of_mul_eq_one (⟨u y, hyS⟩ : S) (Subtype.val_injective ?_)
      change (aeval (⟨P.X, hXS⟩ : S) P.g : P.Ring) * u y = 1
      rw [hval, mul_comm]; exact hy
    let w := P.lift _ hS
    have hw : S.val.comp w = AlgHom.id A P.Ring :=
      StandardEtalePair.hom_ext (by simp [w])
    intro z
    have : (w z : P.Ring) = z := congrArg (fun φ => φ z) hw
    obtain ⟨t, ht⟩ := (w z).2
    exact ⟨t, ht.trans this⟩
  -- the pointed neighbourhood over `A'`
  let β : D →ₐ[A'] ResidueField D := IsScalarTower.toAlgHom A' D (ResidueField D)
  have hβ : ∀ b, β b = 0 ↔ b ∈ maximalIdeal D := fun b => residue_eq_zero_iff b
  let ν' : P.Ring →ₐ[A'] D := ν.restrictScalars A'
  let N' : PtNbhd A' (ResidueField D) := ⟨P', (β.comp ν').comp u⟩
  have huniq := stage_lift_unique β hβ N' (h.comp (toShAlg N')) (ν'.comp u)
    (fun y => by
      change residue D (h (toSh N' y)) = _
      rw [hh, Φ_toSh]) (fun y => rfl)
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := hu z
  exact ⟨toSh N' y, congrArg (fun φ => φ y) huniq⟩

include hσ hh in
/-- **Images of étale `A`-algebras lie in the image of `h`.** -/
theorem range_subset_of_etale (E : Type u) [CommRing E] [Algebra A E] [Algebra.Etale A E]
    (θ : E →ₐ[A] D) : Set.range θ ⊆ Set.range h := by
  let ψ : E →ₐ[A] ResidueField D := (IsScalarTower.toAlgHom A D (ResidueField D)).comp θ
  let Q := RingHom.ker ψ.toRingHom
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := A) Q
  obtain ⟨Pr⟩ := hst.nonempty_standardEtalePresentation
  have hu : IsUnit (θ f) := by
    by_contra hn
    apply hfQ
    change residue D (θ f) = 0
    rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]; exact hn
  let θ' : Localization.Away f →ₐ[A] D :=
    { IsLocalization.Away.lift f (g := θ.toRingHom) hu with
      commutes' := fun r => by
        change (IsLocalization.Away.lift f (g := θ.toRingHom) hu)
          (algebraMap A (Localization.Away f) r) = _
        rw [IsScalarTower.algebraMap_apply A E (Localization.Away f),
          IsLocalization.Away.lift_eq]
        exact θ.commutes r }
  have hsub := range_subset_of_pair hσ h hh Pr.P (θ'.comp Pr.equivRing.symm.toAlgHom)
  rintro _ ⟨t, rfl⟩
  refine hsub ⟨Pr.equivRing (algebraMap E _ t), ?_⟩
  change θ' (Pr.equivRing.symm (Pr.equivRing _)) = _
  rw [AlgEquiv.symm_apply_apply]
  exact IsLocalization.Away.lift_eq f hu t

include hσ hh in
/-- **The lift `Sh A' k → D` is surjective.** -/
theorem surjective_of_lift (hD : StableAdams.EtaleHomotopyType.IsIndEtale A D) : Function.Surjective h := by
  intro d
  obtain ⟨E, _, _, hE, θ, hθ⟩ := isIndEtale_of_colimit hD {d}
  exact range_subset_of_etale hσ h hh E θ (hθ (by simp))

end StableAdams.HenselianJoin
