module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.MappingSpaceInvariance
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Covariant mapping-space invariance for the injective level model

* `tensor_initial_isInitial`: in a braided closed monoidal category `I ⊗ M` is initial for
  initial `I` (generic support).
* `mapU_initial_isTerminal`: `Map(⊥, X) = *` (underlying simplicial set), since `⊥ ∧_𝕊 F₀K` is
  initial (`TK_initial_isInitial`).
* `injLevel_map_invariance_right`: for every spectrum `A` (all are injectively cofibrant) and a
  level weak map `w : X ⟶ Y` between injective-fibrant spectra, `Map(A, w)` is a Kan–Quillen weak
  equivalence (generic `MapInv.isWeakEquivalence_map_right`).
* `injLevel_mapping_complex_kan`: `Map(A, Z)` is a Kan complex for injective-fibrant `Z`.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory Opposite

namespace StableAdams.SectionedFibrationClassification.SymSp.Inj

noncomputable section

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp ProjLevel

section generic

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]

/-- Generic: `I ⊗ M` is initial for `I` initial (braided closed monoidal). -/
def tensor_initial_isInitial {I : C} (hI : IsInitial I) (M : C) : IsInitial (I ⊗ M) := by
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorLeft M) :=
    (ihom.adjunction M).leftAdjoint_preservesColimits.preservesColimitsOfShape
  exact (IsInitial.isInitialObj (tensorLeft M) I hI).ofIso (β_ M I)

end generic

/-- `⊥ ∧_𝕊 F₀K` is initial. -/
def TK_initial_isInitial {I : SymmetricSpectrum} (hI : IsInitial I) (K : PointedSSet.{0}) :
    IsInitial ((TK.obj I).obj K) :=
  tensor_initial_isInitial hI _

/-- **`Map(⊥, X) = *`** (underlying simplicial set). -/
def mapU_initial_isTerminal {I : SymmetricSpectrum} (hI : IsInitial I) (X : SymmetricSpectrum) :
    IsTerminal ((MapU.obj (op I)).obj X) :=
  IsTerminal.ofUniqueHom (fun K => mapUAdj₂.homEquiv ((TK_initial_isInitial hI _).to X))
    (fun K g => mapUAdj₂.homEquiv.symm.injective ((TK_initial_isInitial hI _).hom_ext _ _))

instance (X : SymmetricSpectrum) : PreservesLimitsOfShape (Discrete PEmpty.{1}) (MapU.flip.obj X) :=
  MapInv.preservesTerminal_flip_of_adj₂ mapUAdj₂ (fun _ h K => TK_initial_isInitial h _) X

lemma isFibrant_iff_injFib (Z : SymmetricSpectrum) :
    letI := injLevelModel
    IsFibrant Z ↔ injFib (terminal.from Z) := by
  letI := injLevelModel
  rw [isFibrant_iff, HomotopicalAlgebra.fibration_iff]
  rfl

/-- **Covariant mapping-space invariance**: for every spectrum `A` and a level weak map
`w : X ⟶ Y` between injective-fibrant spectra, `Map(A, w)` is a Kan–Quillen weak equivalence. -/
theorem injLevel_map_invariance_right (A : SymmetricSpectrum) {X Y : SymmetricSpectrum}
    (hX : injFib (terminal.from X)) (hY : injFib (terminal.from Y)) (w : X ⟶ Y) (hw : levelW w) :
    SSetW.IsWeakEquivalence ((MapG.obj (op A)).map w).right := by
  letI := injLevelModel
  haveI : IsFibrant X := (isFibrant_iff_injFib X).2 hX
  haveI : IsFibrant Y := (isFibrant_iff_injFib Y).2 hY
  haveI := inj_isCofibrant A
  haveI : WeakEquivalence w := (weakEquivalence_iff w).2 hw
  exact MapInv.isWeakEquivalence_map_right (Map := MapU) mapU_sm7 A w

/-- `Map(A, Z)` is a Kan complex for injective-fibrant `Z` (every `A`). -/
theorem injLevel_mapping_complex_kan (A Z : SymmetricSpectrum) (hZ : injFib (terminal.from Z)) :
    J.rlp (terminal.from ((MapG.obj (op A)).obj Z).right) ∧
      SSet.KanComplex ((MapG.obj (op A)).obj Z).right := by
  letI := injLevelModel
  haveI : IsFibrant Z := (isFibrant_iff_injFib Z).2 hZ
  haveI := inj_isCofibrant A
  have h := MapInv.rlpJ_terminal (Map := MapU) mapU_sm7 A Z
  exact ⟨h, (SSet.modelCategoryQuillen.fibration_iff _).2 h⟩

end

end StableAdams.SectionedFibrationClassification.SymSp.Inj
