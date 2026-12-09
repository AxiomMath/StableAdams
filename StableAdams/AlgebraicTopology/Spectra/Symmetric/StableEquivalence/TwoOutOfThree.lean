module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Two-out-of-three for the stable classes `W_Ω` and `W_{J_p}`

`Map(-, Z)` is contravariantly functorial on underlying simplicial sets (`mapG_comp_right'`) and
Kan–Quillen weak equivalences satisfy two-out-of-three.  Both cancellation laws are stated for a
commutative square `jE ≫ q' = q ≫ jB` (`WOmega.of_fac_right`, `WOmega.of_fac_left`, and the `W_{J_p}`
versions); the composite enters only through the square, which keeps the kernel check of the
`Map(-, Z)` composition law cheap.  Consequences, on the actual `MorphismProperty` instance path:

* `WOmega.hasTwoOutOfThreeProperty`, `WOmega.isMultiplicative`, `WOmega.respectsIso`;
* `WJp.hasTwoOutOfThreeProperty`, `WJp.isMultiplicative`, `WJp.respectsIso`.
-/

open CategoryTheory Limits Opposite MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- In a commutative square `jE ≫ q' = q ≫ jB` with `jE`, `jB`, `q ∈ W_Ω`, also `q' ∈ W_Ω`. -/
lemma WOmega.of_fac_right {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE} {jB : B ⟶ RB}
    {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hjE : WOmega jE) (hjB : WOmega jB)
    (hw : WOmega q) : WOmega q' := fun Z hZ hZK hZΩ => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (hjB.weak Z hZ hZK hZΩ).comp (hw.weak Z hZ hZK hZΩ)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q'.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (hjE.weak Z hZ hZK hZΩ) h1
  exact h2

/-- In a commutative square `jE ≫ q' = q ≫ jB` with `q'`, `jB`, `q ∈ W_Ω`, also `jE ∈ W_Ω`. -/
lemma WOmega.of_fac_left {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE} {jB : B ⟶ RB}
    {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hq' : WOmega q') (hjB : WOmega jB)
    (hw : WOmega q) : WOmega jE := fun Z hZ hZK hZΩ => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (hjB.weak Z hZ hZK hZΩ).comp (hw.weak Z hZ hZK hZΩ)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map jE.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (hq'.weak Z hZ hZK hZΩ) h1
  exact h2

lemma WOmega.id (X : SymmetricSpectrum) : WOmega (𝟙 X) := WOmega.of_iso (Iso.refl X)

/-- **Two-out-of-three for `W_Ω`.** -/
instance WOmega.hasTwoOutOfThreeProperty : WOmega.HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := WOmega.of_fac_right (Category.id_comp _) (WOmega.id _) hg hf
  of_postcomp f g hg hfg :=
    WOmega.of_fac_left (Category.comp_id (f ≫ g)).symm hg (WOmega.id _) hfg
  of_precomp f g hf hfg :=
    WOmega.of_fac_right (Category.comp_id (f ≫ g)).symm hf (WOmega.id _) hfg

instance WOmega.containsIdentities : WOmega.ContainsIdentities where
  id_mem X := WOmega.id X

instance WOmega.isMultiplicative : WOmega.IsMultiplicative where

instance WOmega.respectsIso : WOmega.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) =>
    WOmega.of_iso (asIso f)

/-- In a commutative square `jE ≫ q' = q ≫ jB` with `jE`, `jB`, `q ∈ W_{J_p}`, also `q' ∈ W_{J_p}`. -/
lemma WJp.of_fac_right {p : ℕ} {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE}
    {jB : B ⟶ RB} {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hjE : WJp p jE) (hjB : WJp p jB)
    (hw : WJp p q) : WJp p q' := fun Z hZ hZp => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (hjB.weak Z hZ hZp).comp (hw.weak Z hZ hZp)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map q'.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left (hjE.weak Z hZ hZp) h1
  exact h2

/-- In a commutative square `jE ≫ q' = q ≫ jB` with `q'`, `jB`, `q ∈ W_{J_p}`, also `jE ∈ W_{J_p}`. -/
lemma WJp.of_fac_left {p : ℕ} {E B RE RB : SymmetricSpectrum} {q : E ⟶ B} {jE : E ⟶ RE}
    {jB : B ⟶ RB} {q' : RE ⟶ RB} (hfac : jE ≫ q' = q ≫ jB) (hq' : WJp p q') (hjB : WJp p jB)
    (hw : WJp p q) : WJp p jE := fun Z hZ hZp => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map (jE ≫ q').op).app Z).right := by
    rw [hfac, mapG_comp_right']
    exact (hjB.weak Z hZ hZp).comp (hw.weak Z hZ hZp)
  rw [mapG_comp_right'] at h1
  have h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.map jE.op).app Z).right :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (hq'.weak Z hZ hZp) h1
  exact h2

lemma WJp.id (p : ℕ) (X : SymmetricSpectrum) : WJp p (𝟙 X) :=
  levelW_le_WJp p _ (levelW_iso (Iso.refl X))

/-- **Two-out-of-three for `W_{J_p}`.** -/
instance WJp.hasTwoOutOfThreeProperty (p : ℕ) : (WJp p).HasTwoOutOfThreeProperty where
  comp_mem _ _ hf hg := WJp.of_fac_right (Category.id_comp _) (WJp.id p _) hg hf
  of_postcomp f g hg hfg :=
    WJp.of_fac_left (Category.comp_id (f ≫ g)).symm hg (WJp.id p _) hfg
  of_precomp f g hf hfg :=
    WJp.of_fac_right (Category.comp_id (f ≫ g)).symm hf (WJp.id p _) hfg

instance WJp.containsIdentities (p : ℕ) : (WJp p).ContainsIdentities where
  id_mem X := WJp.id p X

instance WJp.isMultiplicative (p : ℕ) : (WJp p).IsMultiplicative where

instance WJp.respectsIso (p : ℕ) : (WJp p).RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) =>
    levelW_le_WJp p _ (levelW_iso (asIso f))

end StableAdams.ConnectiveComplexKTheory.SymStab
