module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.NormalizerComparison
public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.Kunneth
import all Mathlib.CategoryTheory.Limits.HasLimits
import all TauCeti.AlgebraicTopology.SimplicialSet.AlexanderWhitney
import all TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

/-!
# Rational homology isomorphisms are stable under finite products

If `f : K ⟶ K'` and `g : L ⟶ L'` induce isomorphisms on rational homology in every degree, so does
`f × g`, by the natural Alexander–Whitney equivalence and the natural Künneth isomorphism
(Tau Ceti). With the product isomorphism of selected bars this gives the finite-product form of the
base comparison: `B_sing (N_n × N_m) → B_sing (GL_n × GL_m)` is a rational homology isomorphism
whenever the base comparisons in ranks `n` and `m` are, in particular for `n, m ≤ 1`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HomologicalComplex (homologyMap homologyMap_comp homologyKunneth homologyKunneth_naturality)

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

section Tensor

variable {K K' L L' : SSet.{0}} (f : K ⟶ K') (g : L ⟶ L')

theorem isIso_homologyMap_tensor_coeff
    (hf : ∀ p, IsIso (homologyMap (SSet.chainComplexMap f ratCoeff) p))
    (hg : ∀ q, IsIso (homologyMap (SSet.chainComplexMap g ratCoeff) q)) (n : ℕ) :
    IsIso (homologyMap (SSet.chainComplexMap (f ⊗ₘ g) (ratCoeff ⊗ ratCoeff)) n) := by
  have hT : IsIso (homologyMap (SSet.chainComplexMap f ratCoeff ⊗ₘ
      SSet.chainComplexMap g ratCoeff) n) := by
    have e := homologyKunneth_naturality (SSet.chainComplexMap f ratCoeff)
      (SSet.chainComplexMap g ratCoeff) n
    have : IsIso (GradedObject.Monoidal.tensorHom
        (fun p ↦ homologyMap (SSet.chainComplexMap f ratCoeff) p)
        (fun q ↦ homologyMap (SSet.chainComplexMap g ratCoeff) q)) :=
      (GradedObject.Monoidal.tensorIso
        (GradedObject.isoMk _ _ fun p ↦ asIso (homologyMap (SSet.chainComplexMap f ratCoeff) p))
        (GradedObject.isoMk _ _ fun q ↦
          asIso (homologyMap (SSet.chainComplexMap g ratCoeff) q))).isIso_hom
    have h2 : IsIso (homologyKunneth (K.chainComplex ratCoeff) (L.chainComplex ratCoeff) n ≫
        homologyMap (SSet.chainComplexMap f ratCoeff ⊗ₘ SSet.chainComplexMap g ratCoeff) n) := by
      erw [← e]; infer_instance
    exact IsIso.of_isIso_comp_left
      (homologyKunneth (K.chainComplex ratCoeff) (L.chainComplex ratCoeff) n) _
  have hAW := SSet.alexanderWhitney_naturality (K := K) (L := L) (R := ratCoeff) (S := ratCoeff) f g
  have hsq := congrArg (fun φ => homologyMap φ n) hAW
  simp only [homologyMap_comp] at hsq
  have i1 : IsIso (homologyMap (SSet.alexanderWhitney K L ratCoeff ratCoeff) n) :=
    ((SSet.eilenbergZilberHomotopyEquiv K L ratCoeff ratCoeff).toHomologyIso n).isIso_hom
  have i2 : IsIso (homologyMap (SSet.alexanderWhitney K' L' ratCoeff ratCoeff) n) :=
    ((SSet.eilenbergZilberHomotopyEquiv K' L' ratCoeff ratCoeff).toHomologyIso n).isIso_hom
  have : IsIso (homologyMap (SSet.chainComplexMap (f ⊗ₘ g) (ratCoeff ⊗ ratCoeff)) n ≫
      homologyMap (SSet.alexanderWhitney K' L' ratCoeff ratCoeff) n) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyMap (SSet.alexanderWhitney K' L' ratCoeff ratCoeff) n)

/-- **Products of rational homology isomorphisms.** -/
theorem isIso_ratHomologyMap_tensor
    (hf : ∀ p, IsIso (SSet.homologyMap f ratCoeff p))
    (hg : ∀ q, IsIso (SSet.homologyMap g ratCoeff q)) (n : ℕ) :
    IsIso (SSet.homologyMap (f ⊗ₘ g) ratCoeff n) := by
  have h := isIso_homologyMap_tensor_coeff f g hf hg n
  let u := (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ ratCoeff).hom
  have hnat := u.naturality (f ⊗ₘ g)
  have hsq := congrArg (fun φ => homologyMap φ n) hnat
  simp only [homologyMap_comp] at hsq
  have iu : ∀ X : SSet.{0}, IsIso (homologyMap (u.app X) n) := fun X =>
    (HomologicalComplex.homologyMapIso
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso (λ_ ratCoeff)).app X) n).isIso_hom
  have := iu (K ⊗ L)
  have := iu (K' ⊗ L')
  have : IsIso (homologyMap (u.app (K ⊗ L)) n ≫
      homologyMap (SSet.chainComplexMap (f ⊗ₘ g) ratCoeff) n) := by
    change IsIso (homologyMap (u.app (K ⊗ L)) n ≫
      homologyMap (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj ratCoeff).map (f ⊗ₘ g)) n)
    rw [← hsq]; infer_instance
  exact IsIso.of_isIso_comp_left (homologyMap (u.app (K ⊗ L)) n) _

end Tensor

end StableAdams.ConnectiveComplexKTheory
