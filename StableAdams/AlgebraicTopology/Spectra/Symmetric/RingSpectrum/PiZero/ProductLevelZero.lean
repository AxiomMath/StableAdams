module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Adjunction
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.Spectra.Symmetric.RingSpectrum.PiZero.LaxMonoidalProductComp
import StableAdams.Tactic.Extensions

@[expose] public section
open CategoryTheory Limits MonoidalCategory Opposite Simplicial
set_option maxHeartbeats 200000
noncomputable section
namespace StableAdams.EilenbergMacLanePiZero
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp
attribute [-instance] CategoryTheory.catToReflQuiver
local instance fixedSphereComm : IsCommMonObj SymmetricSequence.sphere := inferInstance
local instance fixedSequenceCoequalizers : HasCoequalizers SymmetricSequence.{0} := inferInstance

theorem native_lax_product {K : SymmetricSpectrum} [MonObj K]
 (g f : 𝟙_ SymmetricSpectrum ⟶ K) :
 Functor.LaxMonoidal.ε ev0 ≫
  ev0.map ((ρ_ (𝟙_ SymmetricSpectrum)).inv ≫ (g ⊗ₘ f) ≫ MonObj.mul) =
 (ρ_ (𝟙_ PointedSSet)).inv ≫
 ((Functor.LaxMonoidal.ε ev0 ≫ ev0.map g) ⊗ₘ
  (Functor.LaxMonoidal.ε ev0 ≫ ev0.map f)) ≫
 Functor.LaxMonoidal.μ ev0 K K ≫ ev0.map MonObj.mul :=
 lax_unit_product_post ev0 g f MonObj.mul

end StableAdams.EilenbergMacLanePiZero
