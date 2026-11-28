module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# SM7 for the central generating set `J_p`

* `lift_ppSq_of_corner`: `i □ j` lifts against `q` once `Map(i, q)` is a trivial fibration.
* `spPPppIso`: `(i □ (∂Δ[m]₊ → Δ[m]₊)) □ j ≅ i □ ((∂Δ[m]₊ → Δ[m]₊) □ j)` for the `spTensor`
  generator corners (Mathlib pushout-product associator and `ppFreeArrowIso`).
* `ppSq_llp_rlp_genJp` (**SM7 for `J_p`**): `i □ j` is a `J_p`-cofibration for every
  `J_p`-cofibration `i` and pointed mono `j`.
* `rlp_I_mapPre_of_llp_rlp_genJp`, `weak_mapPre_of_llp_rlp_genJp`: mapping a `J_p`-cofibration into a
  `J_p`-fibrant spectrum is a trivial fibration, hence weak.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `i □ j` lifts against `q` whenever the corner map `Map(i, q)` is a trivial fibration and `j` is a
pointed monomorphism. -/
theorem lift_ppSq_of_corner {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (q : E ⟶ B)
    (h : SSet.modelCategoryQuillen.I.rlp (cornerMap i q)) {K L : PointedSSet.{0}} (j : K ⟶ L)
    [Mono j.right] : HasLiftingProperty (ppSq i j).ι q := by
  rw [lift_map_iff i j q (Functor.PullbackObjObj.ofHasPullback MapG i q)]
  exact under_lift j _ h

open MonoidalCategory.Arrow in
/-- **`(i □ (∂Δ[m]₊ → Δ[m]₊)) □ j ≅ i □ ((∂Δ[m]₊ → Δ[m]₊) □ j)`**, for the `spTensor` generator
corner (generic in `i`). -/
noncomputable def spPPppIso {A A' : SymmetricSpectrum} (i : A ⟶ A') (m : ℕ) {K L : PointedSSet.{0}}
    (j : K ⟶ L) :
    CategoryTheory.Arrow.mk (ppSq (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι j).ι ≅
      CategoryTheory.Arrow.mk (ppSq i (ptPP (bdryPlus m) j)).ι :=
  ppSqArrowIso _ j ≪≫ (pushoutProduct.mapIso (spPPIso i m ≪≫ ppSqArrowIso i (bdryPlus m))).app _ ≪≫
    assocPP _ _ _ ≪≫
    (pushoutProduct.obj (CategoryTheory.Arrow.mk i)).mapIso
      ((ppSqArrowIso ((freeSpectrum 0).map (bdryPlus m)) j).symm ≪≫ ppFreeArrowIso 0 _ j) ≪≫
    (ppSqArrowIso i (ptPP (bdryPlus m) j)).symm

/-- A generator corner `i □ (∂Δ[m]₊ → Δ[m]₊)`, tensored with a pointed mono, lifts against `q` when
`Map(i, q)` is a trivial fibration. -/
theorem lift_ppSq_spGen {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (q : E ⟶ B)
    (h : SSet.modelCategoryQuillen.I.rlp (cornerMap i q)) (m : ℕ) {K L : PointedSSet.{0}}
    (j : K ⟶ L) [hj : Mono j.right] :
    HasLiftingProperty (ppSq (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι j).ι q := by
  haveI : Mono (ptPP (bdryPlus m) j).right :=
    (ptPP_mono_weak _ j (plus_right_mono_weak (SSet.boundary.{0} m).ι).1 hj).1
  exact (HasLiftingProperty.iff_of_arrow_iso_left (spPPppIso i m j) q).2
    (lift_ppSq_of_corner i q h _)

/-- The `J_p` generator case. -/
theorem lift_ppSq_arrJp (p : ℕ) (x : JpIdx p) {K L : PointedSSet.{0}} (j : K ⟶ L) [Mono j.right]
    {X Y : SymmetricSpectrum} (q : X ⟶ Y) (hq : (Jp p).rlp q) :
    HasLiftingProperty (ppSq (arrJp p x) j).ι q := by
  exact lift_ppSq_spGen (cylIncl ((freeSpectrum x.1).map (dPoly x.2.2.1 x.2.2.2.1))) q
    (((rlp_genJp_iff p q).1 hq).2 x.1 x.2.2) x.2.1 j

/-- **SM7 for `J_p`**: the pushout product of a `J_p`-cofibration with a pointed monomorphism is a
`J_p`-cofibration. -/
theorem ppSq_llp_rlp_genJp (p : ℕ) {A A' : SymmetricSpectrum} (i : A ⟶ A') (hi : (Jp p).rlp.llp i)
    {K L : PointedSSet.{0}} (j : K ⟶ L) [hj : Mono j.right] : (Jp p).rlp.llp (ppSq i j).ι := by
  intro X Y q hq
  let sqC := Functor.PullbackObjObj.ofHasPullback Gc j q
  rw [lift_cot_iff i j q sqC]
  refine hi _ (fun _ _ g hg => ?_)
  rw [← lift_cot_iff g j q sqC]
  have hJ : J.rlp q := MorphismProperty.antitone_rlp (le_sup_left : genJ ≤ genJp p) _ hq
  rcases hg with hg | hg
  · exact ppSq_llp_rlp_genJ g (le_llp_rlp _ _ hg) j _ hJ
  · obtain ⟨x⟩ := hg
    exact lift_ppSq_arrJp p x j q hq

/-- Mapping a `J_p`-cofibration into a `J_p`-fibrant spectrum is a trivial fibration. -/
theorem rlp_I_cornerMap_of_llp_rlp_genJp (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hf : (Jp p).rlp.llp f) (Z : SymmetricSpectrum) (hZ : (Jp p).rlp (terminal.from Z)) :
    SSet.modelCategoryQuillen.I.rlp (cornerMap f (terminal.from Z)) := by
  rintro _ _ _ ⟨m⟩
  haveI : Mono (bdryPlus m).right := (plus_right_mono_weak (SSet.boundary.{0} m).ι).1
  refine (lift_spTensor_pp_iff f m _).1 ?_
  exact (HasLiftingProperty.iff_of_arrow_iso_left (spPPIso f m) _).2
    (ppSq_llp_rlp_genJp p f hf (bdryPlus m) _ hZ)

/-- **`J_p`-cofibrations are weak in the `J_p`-fibrant mapping class.** -/
theorem rlp_I_mapPre_of_llp_rlp_genJp (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hf : (Jp p).rlp.llp f) (Z : SymmetricSpectrum) (hZ : (Jp p).rlp (terminal.from Z)) :
    SSet.modelCategoryQuillen.I.rlp (mapPre f Z).right :=
  rlp_I_app_of_corner MapG f Z isTerminal_mapG_terminal
    (rlp_I_cornerMap_of_llp_rlp_genJp p f hf Z hZ)

/-- **`J_p`-cofibrations are weak equivalences of mapping complexes into every `J_p`-fibrant
spectrum** (arbitrary attaching objects). -/
theorem weak_mapPre_of_llp_rlp_genJp (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hf : (Jp p).rlp.llp f) (Z : SymmetricSpectrum) (hZ : (Jp p).rlp (terminal.from Z)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right :=
  StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (rlp_I_mapPre_of_llp_rlp_genJp p f hf Z hZ)

end StableAdams.ConnectiveComplexKTheory.SymStab
