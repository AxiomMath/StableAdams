module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.Spectrification.Cylinder
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.InvariantExtension
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Diagonal
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invariant extensions through the Segal interval comparison

The Γ extension is constructed from its base map and constant full-interval map.
Spectrification and the bound cylinder comparison give the retained spectral
invariant extension, with no change of interval, sphere order, or target model.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra StableAdams.HomotopyCoequalizerCylinder
noncomputable section
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual Γ projection agrees with the retained spectral interval projection. -/
theorem nabla_intervalProjection (B : GammaSpace.{u}) :
    nablaTensInv B interval ≫ GammaSpace.nablaMap (tensEps B interval) =
      intervalProjection B.nabla := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | y
  · exact (((intervalProjection B.nabla).f n |>.app k).map_point).symm
  · rfl

variable {B C : GammaSpace.{u}} (f : B ⟶ B) (j : B ⟶ C) (hj : f ≫ j = j)

include hj in
/-- Invariance identifies the actual ordered two-point map with the constant map. -/
theorem endptGamma_invariant :
    endptGamma (𝟙 B) f ≫ j = tensEps B twoPoints ≫ j := by
  apply gamma_hom_ext
  intro S
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x y
  rcases y with _ | ⟨_ | _⟩
  · rfl
  · rfl
  · exact congrFun (congrArg Pointed.Hom.toFun
      (congrArg (fun m : B ⟶ C => (m.hom.app S).app k) hj)) x

include hj in
/-- The full constant interval map and the base map form the literal Γ pushout cocone. -/
theorem gammaInvariant_cocone :
    tensMapR B ends ≫ (tensEps B interval ≫ j) = endptGamma (𝟙 B) f ≫ j := by
  rw [← Category.assoc, tensEps_natK]
  exact (endptGamma_invariant f j hj).symm

/-- Extension of a strictly invariant Γ map over the actual ordered interval pushout. -/
def gammaInvariantExtension : gammaCylinder (𝟙 B) f ⟶ C :=
  pushout.desc (tensEps B interval ≫ j) j (gammaInvariant_cocone f j hj)

@[simp] theorem gammaInvariantExtension_base :
    gammaBase (𝟙 B) f ≫ gammaInvariantExtension f j hj = j :=
  pushout.inr_desc _ _ _

/-- The entire Γ interval, rather than only the endpoint restrictions, is constant. -/
theorem gammaInvariantExtension_interval :
    gammaHomotopy (𝟙 B) f ≫ gammaInvariantExtension f j hj = tensEps B interval ≫ j :=
  pushout.inl_desc _ _ _

include hj in
/-- The spectrified invariant equation has exactly the retained spectral endpoint types. -/
theorem nabla_invariant :
    GammaSpace.nablaMap f ≫ GammaSpace.nablaMap j = GammaSpace.nablaMap j := by
  change nablaFunctor.map f ≫ nablaFunctor.map j = nablaFunctor.map j
  rw [← Functor.map_comp, hj]

/-- Segal spectrification preserves the literal identity endpoint. -/
theorem nabla_id (B : GammaSpace.{u}) : GammaSpace.nablaMap (𝟙 B) = 𝟙 B.nabla :=
  nablaFunctor.map_id B

/-- The literal endomorphism span, with the spectrified identity endpoint identified. -/
theorem nabla_endomorphismSpan_isPushout :
    IsPushout (coprod.desc (𝟙 B.nabla) (GammaSpace.nablaMap f))
      (endpoints B.nabla) (GammaSpace.nablaMap (gammaBase (𝟙 B) f))
      (nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy (𝟙 B) f)) := by
  have h := nabla_parallelSpan_isPushout (𝟙 B) f
  rw [nabla_id] at h
  exact h

/-- The forward comparison for the actual endomorphism cylinder, with identity bound. -/
def endomorphismComparison :
    parallelCylinder (𝟙 B.nabla) (GammaSpace.nablaMap f) ⟶
      (gammaCylinder (𝟙 B) f).nabla :=
  (nabla_endomorphismSpan_isPushout f).isoPushout.inv

/-- The actual base leg of the identity-endpoint specialization. -/
theorem endomorphismComparison_base :
    base (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ endomorphismComparison f =
      GammaSpace.nablaMap (gammaBase (𝟙 B) f) :=
  (nabla_endomorphismSpan_isPushout f).inl_isoPushout_inv

/-- The entire interval leg of the identity-endpoint specialization. -/
theorem endomorphismComparison_interval :
    homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫ endomorphismComparison f =
      nablaTensInv B interval ≫ GammaSpace.nablaMap (gammaHomotopy (𝟙 B) f) :=
  (nabla_endomorphismSpan_isPushout f).inr_isoPushout_inv

/-- The spectrified Γ extension has the exact constant full spectral interval map. -/
theorem spectrifiedInvariant_interval :
    homotopy (𝟙 B.nabla) (GammaSpace.nablaMap f) ≫
        (endomorphismComparison f ≫ GammaSpace.nablaMap (gammaInvariantExtension f j hj)) =
      intervalProjection B.nabla ≫ GammaSpace.nablaMap j := by
  rw [← Category.assoc, endomorphismComparison_interval, Category.assoc]
  change (nablaTensInv B interval ≫ nablaFunctor.map (gammaHomotopy (𝟙 B) f)) ≫
    nablaFunctor.map (gammaInvariantExtension f j hj) = _
  rw [Category.assoc, ← Functor.map_comp, gammaInvariantExtension_interval, Functor.map_comp,
    ← Category.assoc]
  change (nablaTensInv B interval ≫ GammaSpace.nablaMap (tensEps B interval)) ≫
    GammaSpace.nablaMap j = _
  rw [nabla_intervalProjection]

/-- The forward bound comparison carries the Γ extension to the retained spectral extension. -/
theorem comparison_invariantExtension :
    endomorphismComparison f ≫ GammaSpace.nablaMap (gammaInvariantExtension f j hj) =
      ClosedMappingTorus.spectrumInvariantExtension (GammaSpace.nablaMap f)
        (GammaSpace.nablaMap j) (nabla_invariant f j hj) := by
  apply ClosedMappingTorus.spectrumInvariantExtension_unique
  · rw [← Category.assoc, endomorphismComparison_base]
    change nablaFunctor.map (gammaBase (𝟙 B) f) ≫
      nablaFunctor.map (gammaInvariantExtension f j hj) = nablaFunctor.map j
    rw [← Functor.map_comp, gammaInvariantExtension_base]
  · exact spectrifiedInvariant_interval f j hj

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
