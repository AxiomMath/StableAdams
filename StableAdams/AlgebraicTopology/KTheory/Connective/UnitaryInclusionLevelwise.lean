module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.May.LevelOne
import StableAdams.AlgebraicTopology.KTheory.Connective.UnitaryInclusionSingularNerve
import StableAdams.AlgebraicTopology.GammaSpace.May.Special
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unitary inclusion `KGeom → BGL^top(ℂ)` is a levelwise weak equivalence

* `epsOne_incl`: the rank-one identification `ε : 𝒜(𝟏) → 𝒜` is strictly natural for the unitary
  inclusion;
* `isWeakEquivalence_inclΓ_one`: at `𝟏`, `inclΓ` is a Kan–Quillen weak equivalence (conjugate of
  `isWeakEquivalence_singNerveMap_incl` by the isomorphisms `oneSingIso`);
* **`isLevelWeakEquivalence_inclΓ`**: `inclΓ : KGeom ⟶ BGL^top(ℂ)` is a levelwise weak equivalence, by the
  Segal-map naturality, the specialness of both May Γ-spaces and the power invariance.
-/

noncomputable section

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- `BGL^top(ℂ)` is special (May specialness). -/
theorem BGLnat_isSpecial : BGLnat.IsSpecial := GammaSpaceRigidSections.maySingGamma_isSpecial glNatContPermCat

/-- The rank-one identification is natural for the unitary inclusion. -/
theorem epsOne_incl :
    (GammaSpaceRigidSections.arrowOf (GammaSpaceRigidSections.mayMapAt inclFunctor (FinPt.of 1))).comp (GammaSpaceRigidSections.epsOne glNatContPermCat) =
      (GammaSpaceRigidSections.epsOne uContPermCat).comp (GammaSpaceRigidSections.arrowOf inclFunctor) :=
  ContArrowFunctor.ext' rfl rfl

/-- **At `𝟏`, the unitary inclusion is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_inclΓ_one :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map (inclΓ.hom.app (FinPt.of 1))) := by
  have hsq : (GammaSpaceRigidSections.arrowOf (GammaSpaceRigidSections.mayMapAt inclFunctor (FinPt.of 1))).singNerveMap ≫
      (GammaSpaceRigidSections.epsOne glNatContPermCat).singNerveMap =
      (GammaSpaceRigidSections.epsOne uContPermCat).singNerveMap ≫ (GammaSpaceRigidSections.arrowOf inclFunctor).singNerveMap :=
    (ContArrowFunctor.singNerveMap_comp _ _).symm.trans
      ((congrArg ContArrowFunctor.singNerveMap epsOne_incl).trans (ContArrowFunctor.singNerveMap_comp _ _))
  have hU : SSetW.IsWeakEquivalence (GammaSpaceRigidSections.epsOne uContPermCat).singNerveMap :=
    SSetW.isWeakEquivalence_of_isIso (GammaSpaceRigidSections.oneSingIso uContPermCat).hom
  have hG : SSetW.IsWeakEquivalence (GammaSpaceRigidSections.epsOne glNatContPermCat).singNerveMap :=
    SSetW.isWeakEquivalence_of_isIso (GammaSpaceRigidSections.oneSingIso glNatContPermCat).hom
  have h := hU.comp isWeakEquivalence_singNerveMap_incl
  rw [← hsq] at h
  exact SSetW.IsWeakEquivalence.of_comp_left hG h

/-- **`KGeom ⟶ BGL^top(ℂ)` is a levelwise weak equivalence.** -/
theorem isLevelWeakEquivalence_inclΓ : GammaSpace.IsLevelWeakEquivalence inclΓ.hom := by
  have hn : ∀ n : ℕ, SSetW.IsWeakEquivalence (PtSSet.toSSet.map (inclΓ.hom.app (FinPt.of n))) := fun n => by
    have h := (KGeom_isSpecial n).comp (isWeakEquivalence_powMap isWeakEquivalence_inclΓ_one n)
    rw [GammaSpace.segalMap_naturality] at h
    exact SSetW.IsWeakEquivalence.of_comp_left (BGLnat_isSpecial n) h
  exact fun X => hn X.n

end StableAdams.ConnectiveComplexKTheory.KGeom
