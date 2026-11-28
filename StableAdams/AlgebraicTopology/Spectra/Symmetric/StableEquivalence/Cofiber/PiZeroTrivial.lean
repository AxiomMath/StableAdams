module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.Iterate
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.WeakEquivalenceComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.FibrantLevelEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Tower.ColimitFunctoriality
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvarianceCovariant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Spectra with level contractible `R^∞` are stably trivial on `π₀`

* `tkU`, `tkU_nat`: `A ∧ F₀S⁰ ≅ A`, natural in `A`.
* `vtx h`: the vertex of `Map(A, Z)` of a map `h : A ⟶ Z` (the parametrized adjunction `TK ⊣₂ MapG`
  at `S⁰`); `vtx_post`, `vtx_pre`: naturality in both variables; `vtx_surjective`: every vertex
  is of this form.
* **`subsingleton_π₀_of_RInf`**: if `R^∞ C ⟶ *` is a level weak equivalence, then for every
  injective-fibrant level-Kan `Ω`-spectrum `Z`, `π₀ Map(C, Z)` is trivial. A map `g : C ⟶ Z`
  followed by the level weak map `Z ⟶ R^∞ Z ⟶ Z'` (`rInfι_levelW_of_rlp_J`, an injective
  replacement) equals `C ⟶ R^∞ C ⟶ R^∞ Z ⟶ Z'` (`rInfι_natural`), whose vertex comes from the
  weakly contractible `Map(R^∞ C, Z')`; `Map(C, Z) ⟶ Map(C, Z')` is injective on `π₀`.

No `Ω`-spectrum property of `R^∞ C` (semistability) is used.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- `A ∧ F₀S⁰ ≅ A`. -/
def tkU (A : SymmetricSpectrum) : (TK.obj A).obj (𝟙_ PointedSSet.{0}) ≅ A :=
  whiskerLeftIso A freeZeroUnitIso ≪≫ ρ_ A

lemma tkU_nat {A A' : SymmetricSpectrum} (f : A ⟶ A') :
    (TK.map f).app (𝟙_ PointedSSet.{0}) ≫ (tkU A').hom = (tkU A).hom ≫ f := by
  change f ▷ _ ≫ (A' ◁ freeZeroUnitIso.hom ≫ (ρ_ A').hom) =
    (A ◁ freeZeroUnitIso.hom ≫ (ρ_ A).hom) ≫ f
  rw [← Category.assoc, ← whisker_exchange, Category.assoc, rightUnitor_naturality, Category.assoc]

/-- The vertex of `Map(A, Z)` of a map `h : A ⟶ Z`. -/
def vtx {A Z : SymmetricSpectrum} (h : A ⟶ Z) : ((MapG.obj (op A)).obj Z).right _⦋0⦌ :=
  (mapAdj₂.homEquiv ((tkU A).hom ≫ h)).right.app _ (PointedSSet.tensorUnitSimplex _)

lemma vtx_post {A Z Z' : SymmetricSpectrum} (h : A ⟶ Z) (κ : Z ⟶ Z') :
    vtx (h ≫ κ) = ((MapG.obj (op A)).map κ).right.app _ (vtx h) := by
  unfold vtx
  rw [← Category.assoc, mapAdj₂.homEquiv_naturality_three]
  rfl

/-- Precomposition acts on vertices through a simplicial map (`Map(f, Z)`). -/
lemma vtx_pre {A A' : SymmetricSpectrum} (f : A ⟶ A') (Z : SymmetricSpectrum) :
    ∃ Φ : ((MapG.obj (op A')).obj Z).right ⟶ ((MapG.obj (op A)).obj Z).right,
      ∀ h : A' ⟶ Z, vtx (f ≫ h) = Φ.app _ (vtx h) := by
  refine ⟨?Φ, fun h => ?_⟩
  swap
  · unfold vtx
    rw [show (tkU A).hom ≫ f ≫ h = (TK.map f).app (𝟙_ PointedSSet.{0}) ≫ (tkU A').hom ≫ h by
      rw [← Category.assoc, ← tkU_nat, Category.assoc], mapAdj₂.homEquiv_naturality_one,
      Under.comp_right, NatTrans.comp_app, ConcreteCategory.comp_apply]

lemma vtx_surjective {A Z : SymmetricSpectrum} (x : ((MapG.obj (op A)).obj Z).right _⦋0⦌) :
    ∃ h : A ⟶ Z, vtx h = x := by
  refine ⟨(tkU A).inv ≫ mapAdj₂.homEquiv.symm (fromUnit _ x), ?_⟩
  unfold vtx
  rw [Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  change ((MapG.obj (op A)).obj Z).right.map (toZero (op ⦋0⦌)) x = x
  rw [show toZero (op ⦋0⦌) = 𝟙 _ from Subsingleton.elim _ _, Functor.map_id_apply]

/-- **`π₀ Map(C, Z)` is trivial when `R^∞ C` is level contractible.** -/
theorem subsingleton_π₀_of_RInf (C : SymmetricSpectrum) (hC : levelW (terminal.from (RInf C)))
    {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z) (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    Subsingleton ((MapG.obj (op C)).obj Z).right.π₀ := by
  have hJ : J.rlp (terminal.from Z) := (rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩
  obtain ⟨Z', m, -, hm, hZ'⟩ := injLevel_replacement (RInf Z)
  have hκ : levelW (rInfι Z ≫ m) := levelW_comp (rInfι_levelW_of_rlp_J hJ) hm
  have hw := injLevel_map_invariance_right C hZ hZ' (rInfι Z ≫ m) hκ
  have : KanComplex ((MapG.obj (op C)).obj Z).right := (injLevel_mapping_complex_kan C Z hZ).2
  have : KanComplex ((MapG.obj (op C)).obj Z').right := (injLevel_mapping_complex_kan C Z' hZ').2
  have hkw := (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hw)
  -- `Map(R^∞ C, Z')` is weakly contractible
  have hR := injLevel_map_invariance Z' hZ' (terminal.from (RInf C)) hC
  have : KanComplex ((MapG.obj (op (RInf C))).obj Z').right :=
    (injLevel_mapping_complex_kan (RInf C) Z' hZ').2
  have : KanComplex ((MapG.obj (op (⊤_ SymmetricSpectrum))).obj Z').right :=
    (injLevel_mapping_complex_kan _ Z' hZ').2
  have hRk := (SimplicialModelFunctionComplex.riouW_iff_kanW _).1 ((SimplicialModelFunctionComplex.riouW_iff_isWeakEquivalence _).2 hR)
  have hT : IsTerminal ((MapG.obj (op (⊤_ SymmetricSpectrum))).obj Z').right :=
    mapU_initial_isTerminal (CofRed.isInitial_of_isTerminal terminalIsTerminal) Z'
  have hsR : Subsingleton ((MapG.obj (op (RInf C))).obj Z').right.π₀ := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a', rfl⟩ := hRk.1.2 a
    obtain ⟨b', rfl⟩ := hRk.1.2 b
    obtain ⟨u, rfl⟩ := SSet.π₀.mk_surjective a'
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective b'
    rw [vertex_eq_of_isTerminal hT u v]
  -- every class maps to the image of `π₀ Map(R^∞ C, Z')`
  obtain ⟨Φ, hΦ⟩ := vtx_pre (rInfι C) Z'
  have key : ∀ g : C ⟶ Z,
      SSet.mapπ₀ ((MapG.obj (op C)).map (rInfι Z ≫ m)).right (SSet.π₀.mk (vtx g)) =
        SSet.mapπ₀ Φ (SSet.π₀.mk (vtx (RInfMap g ≫ m))) := by
    intro g
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← vtx_post, ← hΦ, ← Category.assoc, ← Category.assoc,
      rInfι_natural]
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨g, rfl⟩ := vtx_surjective x
  obtain ⟨g', rfl⟩ := vtx_surjective y
  apply hkw.1.1
  rw [key g, key g', Subsingleton.elim (SSet.π₀.mk (vtx (RInfMap g ≫ m)))
    (SSet.π₀.mk (vtx (RInfMap g' ≫ m)))]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
