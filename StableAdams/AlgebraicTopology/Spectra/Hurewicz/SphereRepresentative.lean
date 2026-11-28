module

public import StableAdams.AlgebraicTopology.Spectra.Homology.FundamentalClassStableGroup
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalSphere
public import StableAdams.AlgebraicTopology.Spectra.Homology.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.PLocalStableHomotopyGroup
public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.FibrantObjects
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Point-set sphere representatives and `p`-local filtered vanishing

* **`exists_sph_rep`**: for a cofibrant, stably fibrant spectrum `P`, every class `x ∈ π_m P` (every `m : ℤ`) is
  `g_*(ι_m)` for an actual point-set map `g : sph m ⟶ P` from the cofibrant stage sphere, with `ι_m` the
  true fundamental class `fundT m` (`repM`, `Φ0`, `sphIso` and the representability `H_rep`);
* **`tgLc`**: the natural comparison `π_q F ⟶ π_q^{seq}(L_p F)` (actual central unit, then the inverse of the
  `ω`-replacement isomorphism of the `J`-fibrant `L_p F`); **`tgLc_natural`**; **`tgLc_bijective`** when the
  `ω`-representative of `F` is `J_p`-fibrant;
* **`filtered_kill`**: in a small filtered diagram of such `p`-local spectra whose colimit has vanishing
  `π_q^{seq}(L_p -)`, every class of a stage dies at a later stage (`isColimit_piSeq_Lc_colimit`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.RatHur StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

/-! ### Sphere representatives -/

/-- **Every true class of a cofibrant stably fibrant spectrum is represented by an actual map from the stage
sphere.** -/
theorem exists_sph_rep (P : CofSp) (hP : J.rlp (terminal.from P.obj)) (m : ℤ) (x : (trueGroups m).obj P.obj) :
    ∃ g : sph m ⟶ P.obj, (trueGroups m).map g (fundT m) = x := by
  let y := (Φ0 m P).symm x
  let φ := (repM m (ob P)).symm y
  obtain ⟨g, hg⟩ := H_rep (A := Fs m) hP ((sphIso m).inv ≫ φ)
  refine ⟨g, ?_⟩
  have h1 : (trueGroups m).map g (fundT m) =
      Φ0 m P (pmap m (cofibrantToMonoidalHo.map (cofHom (X := Fs m) (Y := P) g)) (fundH m)) :=
    (Φ0_natural m (cofHom (X := Fs m) (Y := P) g) (fundH m)).symm
  rw [h1, fundH, ← repM_comp', ← hg, Iso.hom_inv_id_assoc]
  simp only [φ, y, Equiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-! ### The natural comparison with `π^{seq}(L_p -)` -/

variable (p : ℕ)

theorem Lc_levelW (F : SymmetricSpectrum) : levelW (omegaRepη.app (Lc p F)) :=
  levelW_of_WOmega_of_rlp_terminal _ (omegaRepη_WOmega _)
    (MorphismProperty.antitone_rlp (J_le_Jp' p) _ (Lc_local p F)) (omegaRep_rlp _)

/-- `π^{seq}_q(L_p F) ≅ π_q(L_p F)`. -/
def lcSeqIso (q : ℤ) (F : SymmetricSpectrum) : (piSeq q).obj (Lc p F) ≅ (trueGroups q).obj (Lc p F) :=
  haveI := isIso_piSeq_of_levelW (Lc_levelW p F) q
  asIso ((piSeq q).map (omegaRepη.app (Lc p F)))

/-- **The comparison** `π_q F ⟶ π^{seq}_q(L_p F)`. -/
def tgLc (q : ℤ) (F : SymmetricSpectrum) : (trueGroups q).obj F ⟶ (piSeq q).obj (Lc p F) :=
  (trueGroups q).map (centralUnit p F) ≫ (lcSeqIso p q F).inv

theorem lcSeqIso_natural (q : ℤ) {F F' : SymmetricSpectrum} (f : F ⟶ F') :
    (lcSeqIso p q F).hom ≫ (trueGroups q).map ((LcFun p).map f) =
      (piSeq q).map ((LcFun p).map f) ≫ (lcSeqIso p q F').hom := by
  change (piSeq q).map (omegaRepη.app (Lc p F)) ≫ (piSeq q).map (omegaRep.map ((LcFun p).map f)) =
    (piSeq q).map ((LcFun p).map f) ≫ (piSeq q).map (omegaRepη.app (Lc p F'))
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact (omegaRepη_natural ((LcFun p).map f)).symm

/-- **The comparison is natural.** -/
theorem tgLc_natural (q : ℤ) {F F' : SymmetricSpectrum} (f : F ⟶ F') :
    tgLc p q F ≫ (piSeq q).map ((LcFun p).map f) = (trueGroups q).map f ≫ tgLc p q F' := by
  have hη : f ≫ centralUnit p F' = centralUnit p F ≫ (LcFun p).map f := (centralUnitN p).naturality f
  have hi : (lcSeqIso p q F).inv ≫ (piSeq q).map ((LcFun p).map f) =
      (trueGroups q).map ((LcFun p).map f) ≫ (lcSeqIso p q F').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, lcSeqIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  unfold tgLc
  rw [Category.assoc, hi, ← Category.assoc, ← Functor.map_comp, ← hη, Functor.map_comp, Category.assoc]

theorem tgLc_natural_apply (q : ℤ) {F F' : SymmetricSpectrum} (f : F ⟶ F') (x : (trueGroups q).obj F) :
    (piSeq q).map ((LcFun p).map f) (tgLc p q F x) = tgLc p q F' ((trueGroups q).map f x) :=
  ConcreteCategory.congr_hom (tgLc_natural p q f) x

/-- **The comparison is bijective for `p`-local `F`.** -/
theorem tgLc_bijective (q : ℤ) {F : SymmetricSpectrum} (hF : (Jp p).rlp (terminal.from (omegaRep.obj F))) :
    Function.Bijective (tgLc p q F) := by
  have hw : WOmega (centralUnit p F) :=
    WOmega_of_WJp_of_local p _ (centralUnit_WJp p F) hF (omegaRep_local_of_rlp_Jp p (Lc_local p F))
  have hb := Hom.trueGroups_bij _ hw q
  have hi : Function.Bijective (lcSeqIso p q F).inv := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  change Function.Bijective ((lcSeqIso p q F).inv ∘ ((trueGroups q).map (centralUnit p F)))
  exact hi.comp hb

/-! ### Filtered vanishing -/

/-- **In a filtered diagram of `p`-local spectra whose colimit has vanishing `π^{seq}_q(L_p -)`, every class of a
stage dies at a later stage.** -/
theorem filtered_kill {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ SymmetricSpectrum) (q : ℤ)
    (hD : ∀ k, (Jp p).rlp (terminal.from (omegaRep.obj (D.obj k))))
    (hc : Subsingleton ((piSeq q).obj (Lc p (colimit D)))) (k : K) (x : (trueGroups q).obj (D.obj k)) :
    ∃ (k' : K) (a : k ⟶ k'), (trueGroups q).map (D.map a) x = 0 := by
  have hc' := StableAdams.PLocalPicardGroup.FilteredStable.isColimit_piSeq_Lc_colimit p D q
  have h0 : ((LcFun p ⋙ piSeq q).mapCocone (colimit.cocone D)).ι.app k (tgLc p q (D.obj k) x) =
      ((LcFun p ⋙ piSeq q).mapCocone (colimit.cocone D)).ι.app k 0 := @Subsingleton.elim _ hc _ _
  obtain ⟨l, a, b, hab⟩ := Concrete.isColimit_exists_of_rep_eq (D ⋙ LcFun p ⋙ piSeq q) hc' _ _ h0
  refine ⟨l, a, (tgLc_bijective p q (hD l)).1 ?_⟩
  rw [map_zero, ← tgLc_natural_apply]
  change ((D ⋙ LcFun p ⋙ piSeq q).map a) _ = 0
  rw [hab, map_zero]

end StableAdams.PLocalPicardGroup.InvertibleSpectra
