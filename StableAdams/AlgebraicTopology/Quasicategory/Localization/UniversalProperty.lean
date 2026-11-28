module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.UniversalPropertyUniverseLift
import StableAdams.AlgebraicTopology.Quasicategory.Localization.StandardUniversalProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization universal chain, unconditional

From the unconditional standard-localization universality (`stdLocUniversality`):

* **`stdLocUniversality_lift`**: the universality for the hom-universe lift `(ULiftHom.{u} A, W↑)`;
* **`hammockUP`**: the universal property of the hammock coherent-nerve localization for every
  `A : Type (max u v)`, `Category.{v} A` (literal: `ℓ_A^*` is `CET.T2` at every quasicategory);
* **`restrictionCoreTrivFib`**: the restriction `p_{A,E}` is a trivial fibration at every target
  (`p_{A,E}` lifts against every monomorphism).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty SimplicialCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section General

variable {A : Type (max u v)} [Category.{v} A] (W : MorphismProperty A) [W.IsMultiplicative]

/-- **The standard-localization universality for the hom-universe lift** `(ULiftHom.{u} A, W↑)`
(an object of `Cat.{max u v, max u v}`). -/
theorem stdLocUniversality_lift :
    @StdLocUniversality (HammockUniverseLift.catUp (A := A)) (HammockUniverseLift.liftW (A := A) W)
      (HammockUniverseLift.liftW_cat_mult W) :=
  @RigidificationGraphPushout.stdLocUniversality (HammockUniverseLift.catUp (A := A)) (HammockUniverseLift.liftW (A := A) W)
    (HammockUniverseLift.liftW_cat_mult W)

/-- **The universal property of the hammock coherent-nerve localization**, unconditional, in all universes:
for every quasicategory `E : SSet.{max u v}` the actual restriction
`ℓ_A^* : E^{L(A, W)} ⟶ E^{NA}_W` is a categorical equivalence. -/
theorem hammockUP (E : SSet.{max u v}) [E.Quasicategory] :
    CET.T2 (CTest.resW (ell W) (markN W) (ell_marked W) E) :=
  HammockUniverseLift.hammockUP_of_stdLoc_general W (stdLocUniversality_lift W) E

/-- **The restriction to the marked core is a trivial fibration**, unconditional, at every target: the
original restriction `p_{A,E} : 𝓕(L(A, W), E) ⟶ core(E^{NA}_W)` lifts against every
monomorphism. -/
theorem restrictionCoreTrivFib (E : SSet.{max u v}) [E.Quasicategory] :
    (monomorphisms SSet.{max u v}).rlp (pW W E) :=
  restrictionCoreTrivFib_of_universal W E (hammockUP W E)

end General

end StableAdams.GammaSpaceHomotopyTheory.HammockNerveUniversalProperty
