module

public import StableAdams.Algebra.Category.ModuleCat.ReducedFree.SmashPairing

@[expose] public section

open CategoryTheory MonoidalCategory Finsupp

universe u v
noncomputable section

namespace StableAdams.EilenbergMacLaneRingSpectrum

open StableAdams.ArithmeticFractureSquare.ReducedFree

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

theorem reduced_semilinear_ext {X : Pointed.{u}} {M : Type v}
    [AddCommGroup M] [Module S M] {f g : Lmod R X →ₛₗ[φ] M}
    (h : ∀ x : X, f (e x) = g (e x)) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  exact h x

def coefficientMap (X : Pointed.{u}) : Lmod R X →ₛₗ[φ] Lmod S X :=
  Submodule.mapQ _ _ (Finsupp.mapRange.linearMap φ.toSemilinearMap) (by
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    change Finsupp.mapRange φ φ.map_zero (single X.point 1) ∈ basept S X
    rw [Finsupp.mapRange_single, map_one]
    exact Submodule.mem_span_singleton_self _)

theorem coefficientMap_e (X : Pointed.{u}) (x : X) :
    coefficientMap φ X (e x) = e x := by
  change Submodule.Quotient.mk
    (Finsupp.mapRange φ φ.map_zero (single x 1)) = _
  rw [Finsupp.mapRange_single, map_one]
  rfl

theorem coefficientMap_natural {X Y : Pointed.{u}} (f : X ⟶ Y) (a : Lmod R X) :
    coefficientMap φ Y (Lmap f a) = Lmap f (coefficientMap φ X a) := by
  have h : (coefficientMap φ Y).comp (Lmap f) =
      (Lmap f).comp (coefficientMap φ X) := by
    apply reduced_semilinear_ext
    intro x
    simp only [LinearMap.comp_apply, Lmap_e, coefficientMap_e]
  exact LinearMap.congr_fun h a

theorem coefficientMap_pair (X Y : Pointed.{u}) (a : Lmod R X) (b : Lmod R Y) :
    coefficientMap φ (X ⊗ Y) (pair X Y a b) =
      pair X Y (coefficientMap φ X a) (coefficientMap φ Y b) := by
  have h : (pair (R := R) X Y).compr₂ₛₗ (coefficientMap φ (X ⊗ Y)) =
      ((pair (R := S) X Y).comp (coefficientMap φ X)).compl₂ (coefficientMap φ Y) := by
    apply reduced_semilinear_ext
    intro x
    apply reduced_semilinear_ext
    intro y
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, LinearMap.compl₂_apply,
      coefficientMap_e, pair_e]
  exact congrArg (fun z ↦ z a b) h

end StableAdams.EilenbergMacLaneRingSpectrum
