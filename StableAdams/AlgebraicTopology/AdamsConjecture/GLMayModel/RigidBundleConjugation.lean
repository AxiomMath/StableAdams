module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugationTransformation
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The GL⁺ reset into the base of rigid `GL` bundle

For a continuous internal category `C` and two continuous internal functors `F, G'` into the action category of
`rigidGL n J ∅` (base support: subsingleton sphere coordinates, labels `GL^J × GL_J^+`):

* **`resetNat`**: if `G'` has trivial `GL⁺` coordinates on objects and labels, a continuous `GL^J` conjugator `a₁`
  with `lab F(f) · a₁(tgt f) = a₁(src f) · lab G'(f)` on the `GL^J` labels gives a continuous natural transformation
  `F ⇒ G'`, with component `(a₁(c), F(c)₊⁻¹)` (the `GL⁺` part is forced, by functoriality of `F`).

This reduces HB of `clause3HC_glDiskRigidSections_of_secCyl` to its `GL^J` label condition.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {C : ContArrowCat.{0}} {n : ℕ} {J : Fin n → ℕ}

/-- **The GL⁺ reset into the rigid base.** -/
def resetNat (F G' : ContArrowFunctor C (rigidGL n J ∅).actionCat) (a₁ : C.Ob → ∀ t, (rigidFam n J ∅).G t)
    (ha₁ : Continuous a₁) (hG1 : ∀ c, (show _ × _ from G'.obMap c).2 = 1)
    (hGl : ∀ f, (lab _ (G'.morMap f)).2 = 1)
    (h₁ : ∀ f, (lab _ (F.morMap f)).1 * a₁ (C.tgt f) = a₁ (C.src f) * (lab _ (G'.morMap f)).1) :
    ContArrowFunctor.ContNatTrans F G' :=
  conjNatTrans (rigidGL n J ∅) F G' (fun c => (a₁ c, ((show _ × _ from F.obMap c).2)⁻¹))
    (ha₁.prodMk (continuous_snd.comp F.continuous_obMap).inv)
    (fun c => Prod.ext (Subsingleton.elim _ _) (by
      change (show _ × _ from F.obMap c).2 * ((show _ × _ from F.obMap c).2)⁻¹ = _
      rw [mul_inv_cancel, hG1]))
    (fun f => by
      have ht := F.tgt_morMap f
      have hs := F.src_morMap f
      have h2 : (show _ × _ from F.obMap (C.tgt f)).2 =
          (show _ × _ from F.obMap (C.src f)).2 * (lab _ (F.morMap f)).2 := by
        rw [← ht, ← hs]; rfl
      refine Prod.ext (h₁ f) ?_
      change (lab _ (F.morMap f)).2 * ((show _ × _ from F.obMap (C.tgt f)).2)⁻¹ =
        ((show _ × _ from F.obMap (C.src f)).2)⁻¹ * (lab _ (G'.morMap f)).2
      rw [h2, hGl, mul_one, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul])

end StableAdams.SectionedFibrationClassification.FracQ
