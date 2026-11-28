module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.Generators
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LevelwiseLimits
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functorial cofibrant replacement of symmetric spectra

* `cofRep`, `cofRepπ`: the functorial projective cofibrant replacement given by Mathlib's small
  object argument for `I = genI` (factor `⊥ ⟶ X` as an `I`-cofibration followed by an
  `I`-injective map); `cofRepπ` is componentwise in `genI.rlp` (`cofRepπ_rlp`) and `cofRep X` is
  projectively cofibrant (`cofRep_cofibrant`);
* `QD D = D ⋙ cofRep`: the componentwise cofibrant replacement of a diagram `D`.
-/

open CategoryTheory Limits MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

noncomputable section

/-- `X ↦ (⊥ ⟶ X)`. -/
def initArrow : SymmetricSpectrum ⥤ CategoryTheory.Arrow SymmetricSpectrum where
  obj X := CategoryTheory.Arrow.mk (initial.to X)
  map g := CategoryTheory.Arrow.homMk (𝟙 _) g (initial.hom_ext _ _)
  map_id _ := by ext <;> rfl
  map_comp _ _ := by ext <;> simp

/-- The small-object functorial factorization for `I`. -/
abbrev cofData : FunctorialFactorizationData genI.rlp.llp genI.rlp :=
  functorialFactorizationData genI.rlp.llp genI.rlp

/-- The functorial projective cofibrant replacement. -/
def cofRep : SymmetricSpectrum ⥤ SymmetricSpectrum := initArrow ⋙ cofData.Z

/-- The augmentation `Q X ⟶ X`. -/
def cofRepπ : cofRep ⟶ 𝟭 SymmetricSpectrum where
  app X := cofData.p.app (initArrow.obj X)
  naturality _ _ g := cofData.p.naturality (initArrow.map g)

theorem cofRepπ_rlp (X : SymmetricSpectrum) : genI.rlp (cofRepπ.app X) :=
  cofData.hp _

theorem cofRep_cofibrant (X : SymmetricSpectrum) : genI.rlp.llp (initial.to (cofRep.obj X)) := by
  have h := cofData.hi (initArrow.obj X)
  have e : cofData.i.app (initArrow.obj X) = initial.to (cofRep.obj X) := initial.hom_ext _ _
  rw [e] at h
  exact h

variable {J : Type} [SmallCategory J]

/-- The componentwise cofibrant replacement of a diagram. -/
abbrev QD (D : J ⥤ SymmetricSpectrum) : J ⥤ SymmetricSpectrum := D ⋙ cofRep

end

end StableAdams.ConnectiveComplexKTheory.SymStab
