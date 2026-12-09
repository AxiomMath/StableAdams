module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Generators.PolygonalCircle
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Simplicial
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.PolygonCollapse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.FreeCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free spectra on pointed weak equivalences, and the comparison `A = Map(F_n a_s, Z)`

* **`freeMap_levelW_of_weak`** (Ken Brown for `F_n`): for a pointed map `f` whose underlying map is a
  Kan–Quillen weak equivalence, `F_n f` is a level weak equivalence. Factor `f` as a monomorphism `i`
  followed by an `I`-injective `p` (small object argument), choose a pointed section `σ` of `p`; `F_n i`,
  `F_n σ` are `J₀`-cofibrations (`free_trivCof`), hence level weak, and `F_n σ ≫ F_n p = 𝟙`.
* **`mapPre_freeMap_weak_of_weak`**: then `Map(F_n f, Z)` is weak for every `J`-fibrant
  (level-Kan `Ω`) spectrum `Z` (`WOmega_iff_of_cof`).
* **`aComparison_weak`**: the actual comparison `A = Map(F_n a_s, Z) : Map(F_n C, Z) ⟶ Map(F_n C_s, Z)`
  is a weak equivalence (`aPoly_weak`).
-/

open CategoryTheory Limits MorphismProperty Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open SSet.modelCategoryQuillen

noncomputable section

lemma levelW_of_section {E F : SymmetricSpectrum} {σ : F ⟶ E} {p : E ⟶ F} (h : σ ≫ p = 𝟙 F)
    (hσ : levelW σ) : levelW p := fun n => by
  have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lev n σ ≫ lev n p) := by
    rw [← lev_comp, h]
    show StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((levF n).map (𝟙 F))
    rw [CategoryTheory.Functor.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right (hσ n) h1

lemma levelW_comp' {E F G : SymmetricSpectrum} {f : E ⟶ F} {g : F ⟶ G} (hf : levelW f)
    (hg : levelW g) : levelW (f ≫ g) := fun n => by
  rw [lev_comp]; exact (hf n).comp (hg n)

/-- **Ken Brown for `F_n`.** -/
theorem freeMap_levelW_of_weak (n : ℕ) {K L : PointedSSet.{0}} (f : K ⟶ L)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) : levelW ((freeSpectrum n).map f) := by
  let D : FunctorialFactorizationData SSet.modelCategoryQuillen.I.{0}.rlp.llp SSet.modelCategoryQuillen.I.{0}.rlp :=
    functorialFactorizationData _ _
  let M := D.Z.obj (Arrow.mk (f.right : K.right ⟶ L.right))
  let i : K.right ⟶ M := D.i.app (Arrow.mk (f.right : K.right ⟶ L.right))
  let p : M ⟶ L.right := D.p.app (Arrow.mk (f.right : K.right ⟶ L.right))
  have hfac : i ≫ p = f.right := D.fac_app
  have hp : SSet.modelCategoryQuillen.I.rlp p := D.hp _
  have hpw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence p := StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex.weak_of_rlp_I hp
  have hi : Mono i := by
    have h0 : SSet.modelCategoryQuillen.I.rlp.llp i := D.hi (Arrow.mk (f.right : K.right ⟶ L.right))
    rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.llp_rlp_I] at h0
    exact h0
  have hiw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence i :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hpw (by rw [hfac]; exact hf)
  let Mp : PointedSSet.{0} := Under.mk (K.hom ≫ i)
  let i' : K ⟶ Mp := Under.homMk i rfl
  let p' : Mp ⟶ L := Under.homMk p (by
    change (K.hom ≫ i) ≫ p = L.hom
    rw [Category.assoc, hfac, Under.w f])
  have hL : SSet.modelCategoryQuillen.I.rlp.llp L.hom := by
    rw [StableAdams.GammaSpaceHomotopyTheory.KanQuillen.llp_rlp_I]
    exact SSet.stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq (K.hom ≫ i) L.hom p (𝟙 L.right) := ⟨by
    rw [Category.assoc, hfac, Under.w f, Category.comp_id]⟩
  have := hL _ hp
  let σ : L.right ⟶ M := sq.lift
  let σ' : L ⟶ Mp := Under.homMk σ sq.fac_left
  have hσp : σ ≫ p = 𝟙 _ := sq.fac_right
  have hσm : Mono σ := mono_of_mono_fac hσp
  have hσw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence σ :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hpw
      (by rw [hσp]; exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
  have hFi : levelW ((freeSpectrum n).map i') :=
    genJ0_cof_levelW _ (free_trivCof n i' hi hiw)
  have hFσ : levelW ((freeSpectrum n).map σ') :=
    genJ0_cof_levelW _ (free_trivCof n σ' hσm hσw)
  have hFp : levelW ((freeSpectrum n).map p') := levelW_of_section (by
    rw [← CategoryTheory.Functor.map_comp,
      show σ' ≫ p' = 𝟙 L from Under.UnderMorphism.ext hσp, CategoryTheory.Functor.map_id]) hFσ
  have hf' : f = i' ≫ p' := Under.UnderMorphism.ext hfac.symm
  rw [hf', CategoryTheory.Functor.map_comp]
  exact levelW_comp' hFi hFp

/-- `Map(F_n f, Z)` is weak for pointed weak `f` and `J`-fibrant `Z`. -/
theorem mapPre_freeMap_weak_of_weak (n : ℕ) {K L : PointedSSet.{0}} (f : K ⟶ L)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f.right) {Z : SymmetricSpectrum}
    (hZ : J.rlp (terminal.from Z)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre ((freeSpectrum n).map f) Z).right :=
  (WOmega_iff_of_cof _ (free_cof_initial n K) (free_cof_initial n L)).1
    (levelW_le_WOmega _ (freeMap_levelW_of_weak n f hf)) Z hZ

/-- **The actual comparison `A = Map(F_n a_s, Z)` is a weak equivalence** for every level-Kan
`Ω`-spectrum `Z`. -/
theorem aComparison_weak (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre ((freeSpectrum n).map (aPoly s hs)) Z).right :=
  mapPre_freeMap_weak_of_weak n (aPoly s hs) (aPoly_weak s hs)
    ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
