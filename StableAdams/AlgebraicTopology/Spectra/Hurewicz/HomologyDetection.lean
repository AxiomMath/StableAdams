module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.KillingStage
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.EilenbergMacLaneCoefficients
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.TensorMappingCone
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.BottomDegree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Map-level homology detection for `p`-locally bounded below spectra

For an actual map `f : E ⟶ E'` of symmetric spectra with actual derived cofiber `C(Qf) = qcof f`:

* **`qcof_homology_zero`**: if `f` induces bijections on `H_*(-; ℤ_(p))` in every degree, then
  `H_*(C(Qf); ℤ_(p)) = 0` (coefficient long exact sequence `Spec.les_exact_target`, `les_exact_cone`,
  `les_exact_source`, with the replacement comparison along `cofRepπ`);
* **`qcof_lpi_lower`**: if `π_q^{(p)} E = π_q^{(p)} E' = 0` for `q < a`, then `π_q^{(p)} C(Qf) = 0` for `q < a`
  (true-group Puppe sequence of `S_(p) ◁ Qf` and the cone–tensor identification `attIso`);
* **`lpiMap_bijective_of_cone`**: if `π_*^{(p)} C(Qf) = 0` in all degrees then `π_*^{(p)} f` is bijective in all
  degrees; **`WJp_of_lpi_cone`**: then `f` is a `p`-local equivalence (`WJp_iff_smash_WOmega`,
  `WOmega_iff_piSeq_omegaRep`);
* **`homology_iso_WJp`**: **an actual map between `p`-locally bounded below spectra inducing isomorphisms on all
  `H_*(-; ℤ_(p))` is a `p`-local equivalence** (with `lpi_vanish_of_homology`, the bounded-below detection).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab

variable (p : ℕ)

/-! ### Homology of the derived cofiber -/

/-- `H_i(Qf; K)` is onto when `H_i(f; K)` is (replacement squares along `cofRepπ`). -/
theorem hmapAdd_Q_surjective (K : SymmetricSpectrum) (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E')
    (hf : Function.Surjective (Hom.hmapAdd K i f)) : Function.Surjective (Hom.hmapAdd K i (cofRep.map f)) := by
  have sq : K ◁ cofRep.map (cofRep.map f) ≫ K ◁ cofRep.map (cofRepπ.app E') =
      K ◁ cofRep.map (cofRepπ.app E) ≫ K ◁ cofRep.map f := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp,
      ← Functor.map_comp, cofRepπ.naturality]
    rfl
  have hw : ∀ X : SymmetricSpectrum, WOmega (K ◁ cofRep.map (cofRepπ.app X)) := fun X =>
    whiskerLeft_WOmega_of_cof_arbitrary K (cofRep_cofibrant _) (cofRep_cofibrant _) _
      (cofRep_map_WOmega _ (q_WOmega X))
  exact (tg_square _ _ _ _ sq (hw E) (hw E') i).2.2 hf

/-- **The derived cofiber of a `ℤ_(p)`-homology isomorphism has vanishing `ℤ_(p)`-homology.** -/
theorem qcof_homology_zero [Fact p.Prime] {E E' : SymmetricSpectrum} (f : E ⟶ E')
    (hf : ∀ i, Function.Bijective (Spec.hmapA (StableAdams.ArithmeticFractureSquare.PLocal.R p) i f)) (i : ℤ) :
    Subsingleton (Spec.H (StableAdams.ArithmeticFractureSquare.PLocal.R p) i (qcof f)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  let A := StableAdams.ArithmeticFractureSquare.PLocal.R p
  have hQ : Function.Surjective (Hom.hmapAdd (Spec.HA A) (j + 1) (cofRep.map f)) :=
    hmapAdd_Q_surjective (Spec.HA A) (j + 1) f (hf (j + 1)).2
  have hs := Spec.les_exact_source A j f
  have hc := Spec.les_exact_cone A j f
  have ht := Spec.les_exact_target A (j + 1) f
  have hz : ∀ y : Spec.H A (j + 1) (qcof f), y = 0 := by
    intro y
    have h1 : Spec.hmapA A j f (hcofBdry (Spec.HA A) j f y) = 0 := (hs _).2 ⟨y, rfl⟩
    have h2 : hcofBdry (Spec.HA A) j f y = 0 :=
      (injective_iff_map_eq_zero (Spec.hmapA A j f)).1 (hf j).1 _ h1
    obtain ⟨x, rfl⟩ := (hc y).1 h2
    obtain ⟨z, rfl⟩ := hQ x
    exact (ht _).2 ⟨z, rfl⟩
  exact ⟨fun a b => (hz a).trans (hz b).symm⟩

/-! ### `p`-local homotopy of the derived cofiber -/

/-- `π_q^{(p)} C(Qf) ≅ π_q(S_(p) ∧ C(S_(p) ◁ Qf))`-vanishing transfer. -/
theorem lpi_qcof_iff (q : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') :
    Subsingleton (lpi p q (qcof f)) ↔ Subsingleton ((trueGroups q).obj (cA (Rp p ◁ cofRep.map f))) := by
  have hw : WOmega (Rp p ◁ cofRepπ.app (qcof f)) := whiskerLeft_WOmega_of_cof' (Rp_cof p) _ (q_WOmega _)
  have e1 := (AddEquiv.ofBijective _ (Hom.trueGroups_bij _ hw q)).toEquiv.subsingleton_congr
  have e2 := ((trueGroups q).mapIso (TensorCone.attIso (Rp p) (cofRep.map f))).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr
  exact e1.trans e2.symm

/-- **The derived cofiber is `p`-locally bounded below** with the common bound of source and target. -/
theorem qcof_lpi_lower {E E' : SymmetricSpectrum} (f : E ⟶ E') (a : ℤ) (hE : ∀ q < a, Subsingleton (lpi p q E))
    (hE' : ∀ q < a, Subsingleton (lpi p q E')) : ∀ q < a, Subsingleton (lpi p q (qcof f)) := by
  intro q hq
  have hA := tensor_cof (Rp_cof p) (cofRep_cofibrant E)
  have hB := tensor_cof (Rp_cof p) (cofRep_cofibrant E')
  have hinj : Function.Injective ((trueGroups (q - 1)).map (Rp p ◁ cofRep.map f)) := by
    have := hE (q - 1) (by omega)
    exact fun x y _ => Subsingleton.elim x y
  have hsurj : Function.Surjective ((trueGroups q).map (Rp p ◁ cofRep.map f)) := by
    have := hE' q hq
    exact fun y => ⟨0, Subsingleton.elim _ _⟩
  exact (lpi_qcof_iff p q f).2 (cone_subsingleton_of hA hB _ q hinj hsurj)

/-! ### Acyclic cofiber implies `p`-local equivalence -/

theorem lpiMap_bijective_of_cone {E E' : SymmetricSpectrum} (f : E ⟶ E')
    (hC : ∀ q, Subsingleton (lpi p q (qcof f))) (q : ℤ) : Function.Bijective (lpiMap p q f) :=
  tg_bijective_of_cone (tensor_cof (Rp_cof p) (cofRep_cofibrant E)) (tensor_cof (Rp_cof p) (cofRep_cofibrant E'))
    (Rp p ◁ cofRep.map f) q ((lpi_qcof_iff p q f).1 (hC q)) ((lpi_qcof_iff p (q + 1) f).1 (hC (q + 1)))

/-- **A map whose derived cofiber is `p`-locally acyclic is a `p`-local equivalence.** -/
theorem WJp_of_lpi_cone {E E' : SymmetricSpectrum} (f : E ⟶ E') (hC : ∀ q, Subsingleton (lpi p q (qcof f))) :
    WJp p f := by
  refine (WJp_iff_smash_WOmega p f).2 ((WOmega_iff_piSeq_omegaRep _).2 fun q => ?_)
  rw [ConcreteCategory.isIso_iff_bijective]
  exact lpiMap_bijective_of_cone p f hC q

/-! ### Map-level detection -/

/-- **Homology detection for maps**: an actual map between `p`-locally bounded below spectra inducing
isomorphisms on `H_*(-; ℤ_(p))` in every degree is a `p`-local equivalence. -/
theorem homology_iso_WJp [Fact p.Prime] {E E' : SymmetricSpectrum} (f : E ⟶ E')
    (hE : ∃ a : ℤ, ∀ q < a, Subsingleton (lpi p q E)) (hE' : ∃ a : ℤ, ∀ q < a, Subsingleton (lpi p q E'))
    (hf : ∀ i, Function.Bijective (Spec.hmapA (StableAdams.ArithmeticFractureSquare.PLocal.R p) i f)) : WJp p f := by
  obtain ⟨a, ha⟩ := hE
  obtain ⟨a', ha'⟩ := hE'
  have hlow := qcof_lpi_lower p f (min a a') (fun q hq => ha q (by omega)) (fun q hq => ha' q (by omega))
  exact WJp_of_lpi_cone p f
    (lpi_vanish_of_homology p (qcof f) (min a a') hlow (qcof_homology_zero p f hf))

end StableAdams.PLocalPicardGroup.InvertibleSpectra
