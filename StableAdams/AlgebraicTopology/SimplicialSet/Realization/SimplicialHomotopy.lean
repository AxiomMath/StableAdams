module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

/-- The standard linear parametrization of the realized oriented simplicial interval. -/
def realizedPrismInterval :
    Path (endPt.{u} 0) (endPt.{u} 1) where
  toFun := Spectrum.intervalHomeo
  continuous_toFun := Spectrum.intervalHomeo.continuous
  source' := by
    rw [Spectrum.intervalHomeo_zero, simplex_eq_map, ← SSet.yonedaEquiv_symm_comp]
    rw [SSet.yonedaEquiv_symm_zero]
    rfl
  target' := by
    rw [Spectrum.intervalHomeo_one, simplex_eq_map, ← SSet.yonedaEquiv_symm_comp]
    rw [SSet.yonedaEquiv_symm_zero]
    rfl

variable {A B : SSet.{u}} {f g : A ⟶ B}
  (H : A ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
  (γ : Path (endPt.{u} 0) (endPt.{u} 1))

/-- Realize a prism using the prescribed parametrization of its interval. -/
def realizedPrism : ((SSet.toTop.map f).hom).Homotopy (SSet.toTop.map g).hom where
  toFun t := (SSet.toTop.map H).hom ((productHomeoOfCompact A Δ[1]).symm (t.2, γ t.1))
  continuous_toFun := (SSet.toTop.map H).hom.continuous.comp
    ((productHomeoOfCompact A Δ[1]).symm.continuous.comp
      (continuous_snd.prodMk (γ.continuous.comp continuous_fst)))
  map_zero_left a := by
    change (SSet.toTop.map H) ((productHomeoOfCompact A Δ[1]).symm (a, γ 0)) =
      (SSet.toTop.map f) a
    rw [γ.source, ← productHomeo_toTop_lift, Homeomorph.symm_apply_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← h₀]
    rfl
  map_one_left a := by
    change (SSet.toTop.map H) ((productHomeoOfCompact A Δ[1]).symm (a, γ 1)) =
      (SSet.toTop.map g) a
    rw [γ.target, ← productHomeo_toTop_lift, Homeomorph.symm_apply_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← h₁]
    rfl

/-- Cubical homotopy-group maps at the two ends of a realized prism differ by
the exact transport along its marked track. -/
theorem realizedPrism_basepointChange (a : SSet.toTop.obj A) (n : ℕ)
    (b : HomotopyGroup (Fin n) (SSet.toTop.obj A) a) :
    basepointChange (homotopyTrack (realizedPrism H h₀ h₁ γ) a) n
      (homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a b) =
      homotopyGroupMap (Fin n) (SSet.toTop.map g).hom a b := by
  exact basepointChange_homotopy (realizedPrism H h₀ h₁ γ) a n b

include H h₀ h₁ γ in
/-- The same prism transport preserves bijectivity of the induced map. -/
theorem realizedPrism_bijective_iff (a : SSet.toTop.obj A) (n : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a) ↔
      Function.Bijective (homotopyGroupMap (Fin n) (SSet.toTop.map g).hom a) := by
  let τ := basepointChange (homotopyTrack (realizedPrism H h₀ h₁ γ) a) n
  have e := funext (realizedPrism_basepointChange H h₀ h₁ γ a n)
  change (τ ∘ homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a) =
    homotopyGroupMap (Fin n) (SSet.toTop.map g).hom a at e
  rw [← e]
  refine ⟨τ.bijective.comp, fun h => ?_⟩
  have he : τ.symm ∘ (τ ∘ homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a) =
      homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a :=
    funext (fun c => τ.symm_apply_apply _)
  rw [← he]
  exact τ.symm.bijective.comp h

/-- Degreewise bijectivity is invariant under the simplicial homotopy
relation, even when the vertex moves along the supplied prisms. -/
theorem simpHomotopic_realizedPi_bijective_iff
    (h : StableAdams.SectionedFibrationClassification.SimpWeak.SimpHomotopic f g) (a : SSet.toTop.obj A) (n : ℕ) :
    Function.Bijective (homotopyGroupMap (Fin n) (SSet.toTop.map f).hom a) ↔
      Function.Bijective (homotopyGroupMap (Fin n) (SSet.toTop.map g).hom a) := by
  induction h with
  | rel f g h =>
    obtain ⟨L⟩ := h
    exact realizedPrism_bijective_iff L.h L.h₀ L.h₁ realizedPrismInterval a n
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂

end StableAdams.EvenPicardSpectrum.MayRectification
