module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SphereUnitIdentity
import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.PostcompositionAdditive
import StableAdams.RingTheory.Localization.AtPrime.IntAddEndomorphism
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CategoryTheory.catToReflQuiver
noncomputable section

namespace StableAdams.LocalSphereUnitEndomorphism
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.SmashingLocalization StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.ConnectiveComplexKTheory.CWTransport.SphereUnit
open StableAdams.EtaleHomotopyType.LocalSphere StableAdams.ArithmeticFractureSquare.PLocal

variable (p : ℕ) [Fact p.Prime]

def unitEndEquiv : End (𝟙_ (HP p)) ≃ R p :=
  End.homEquiv.trans (((Iso.refl _).homCongr (eQ p)).trans
    ((unitEquivP p (𝟙_ SymmetricSpectrum)).trans (localSpherePiZeroEquiv p).toEquiv))

theorem unitEndEquiv_apply (f : End (𝟙_ (HP p))) :
    unitEndEquiv p f = localSpherePiZeroEquiv p
      (unitEquivP p (𝟙_ SymmetricSpectrum) (f.asHom ≫ (eQ p).hom)) := by
  change localSpherePiZeroEquiv p
    (unitEquivP p (𝟙_ SymmetricSpectrum) (𝟙 _ ≫ f.asHom ≫ (eQ p).hom)) = _
  rw [Category.id_comp]

theorem unitEndEquiv_id : unitEndEquiv p (.of (𝟙 _)) = 1 := by
  rw [unitEndEquiv_apply, Category.id_comp]
  exact localSpherePiZeroEquiv_eQ p

theorem unitEndEquiv_post_additive (g : End (𝟙_ (HP p))) :
    ∃ a : R p →+ R p, ∀ f : End (𝟙_ (HP p)),
      unitEndEquiv p (.of (f.asHom ≫ g.asHom)) = a (unitEndEquiv p f) := by
  obtain ⟨a, ha⟩ := unitEquivP_post_additive p ((eQ p).inv ≫ g.asHom ≫ (eQ p).hom)
  let e := localSpherePiZeroEquiv p
  refine ⟨e.toAddMonoidHom.comp (a.comp e.symm.toAddMonoidHom), fun f => ?_⟩
  rw [unitEndEquiv_apply, unitEndEquiv_apply]
  have hf := ha (f.asHom ≫ (eQ p).hom)
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at hf
  rw [Category.assoc, hf]
  exact (congrArg (fun x => e (a x))
    (e.symm_apply_apply (unitEquivP p (𝟙_ SymmetricSpectrum) (f.asHom ≫ (eQ p).hom)))).symm

theorem unitEndEquiv_comp (f g : End (𝟙_ (HP p))) :
    unitEndEquiv p (.of (f.asHom ≫ g.asHom)) = unitEndEquiv p f * unitEndEquiv p g := by
  obtain ⟨a, ha⟩ := unitEndEquiv_post_additive p g
  have h1 : a 1 = unitEndEquiv p g := by
    have h := ha (.of (𝟙 _))
    rw [unitEndEquiv_id] at h
    exact h.symm.trans (congrArg (unitEndEquiv p) (End.ext (Category.id_comp _)))
  rw [ha, plocalAddHom_eq_mul, h1]

def unitEndMulEquiv : End (𝟙_ (HP p)) ≃* R p where
  toEquiv := unitEndEquiv p
  map_mul' f g := (unitEndEquiv_comp p g f).trans (mul_comm _ _)

def unitAutMulEquiv : Aut (𝟙_ (HP p)) ≃* (R p)ˣ :=
  (Aut.unitsEndEquivAut (𝟙_ (HP p))).symm.trans (Units.mapEquiv (unitEndMulEquiv p))

theorem unitAutMulEquiv_val (a : Aut (𝟙_ (HP p))) :
    (unitAutMulEquiv p a : R p) = unitEndEquiv p (.of a.asIso.hom) := rfl

end StableAdams.LocalSphereUnitEndomorphism
