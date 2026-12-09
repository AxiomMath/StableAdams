module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.GeneratingCofibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.ProjectiveCofibrant
import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite cell spectra in cofiber-sequence form

**`IsLocCellCx p E`**: `E` is built from a zero spectrum by finitely many actual cell attachments `j : E ⟶ E'` whose
derived cofiber `C(Qj)` is a sphere, `[C(Qj)] ≅ S q` in the stable homotopy category `H` for some `q : ℤ` (any
integer), and by `p`-local equivalences in either direction. This is the cofiber-sequence form
`E ⟶ E' ⟶ S^q` of a finite `S`-cell spectrum.

* `qcof_cof_iso`: for a cofibration `j` of cofibrant spectra, `[C(Qj)] ≅ [E' / E]` (`attachedMap_weak`,
  `cofiberAugmentation_weak`);
* `stage_quot_iso`: the quotient of an actual cell attachment along `arrI (n, m)` is the cell `C_m`;
* **`FiniteStage.isLocCellCx`**: every actual finite cell spectrum of the canonical filtered presentation
  (`StableAdams.FiniteCellSpectra.FiniteStage`) is a finite cell spectrum in this sense, its `(n, m)`-cell being the sphere
  `S(m - n)` (`CellSusp.cellSph`).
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
open StableAdams.FiniteCellSpectra CellSusp

variable (p : ℕ)

/-- **Finite `p`-local cell spectra in cofiber-sequence form.** -/
inductive IsLocCellCx : SymmetricSpectrum → Prop
  | zero {E : SymmetricSpectrum} : IsZero E → IsLocCellCx E
  | cell {E E' : SymmetricSpectrum} (j : E ⟶ E') (q : ℤ) :
      Nonempty (ob (Hom.Kq (qcof j)) ≅ hoD.S q) → IsLocCellCx E → IsLocCellCx E'
  | weq {E E' : SymmetricSpectrum} (w : E ⟶ E') : WJp p w → IsLocCellCx E → IsLocCellCx E'
  | weqInv {E E' : SymmetricSpectrum} (w : E' ⟶ E) : WJp p w → IsLocCellCx E → IsLocCellCx E'

/-! ### The derived cofiber of a cofibration is its quotient -/

/-- **`[C(Qj)] ≅ [E' / E]`** for a cofibration `j : E ⟶ E'` of cofibrant spectra. -/
def qcof_cof_iso {E E' : SymmetricSpectrum} (j : E ⟶ E') (hE : IsCof E) (hE' : IsCof E')
    (hj : genI.rlp.llp j) : ob (Hom.Kq (qcof j)) ≅ ob ⟨cofA j, cofA_cof j hj⟩ :=
  let I0 := intervalSpectrum
  let e0 := intervalEnd 0
  let e1 := intervalEnd 1
  have hQE : IsCof (cofRep.obj E) := cofRep_cofibrant E
  have hQE' : IsCof (cofRep.obj E') := cofRep_cofibrant E'
  have w : cofRep.map j ≫ cofRepπ.app E' = cofRepπ.app E ≫ j := cofRepπ.naturality j
  let B1 : CofSp := ⟨qcof j, attached_cof _ hQE hQE'⟩
  let B2 : CofSp := ⟨attachedCone I0 e0 e1 j, attached_cof _ hE hE'⟩
  isoOfW (X := Hom.Kq (qcof j)) (Y := B1) (cofRepπ.app _) (q_WOmega _) ≪≫
    isoOfW (X := B1) (Y := B2) (attachedMap I0 e0 e1 (cofRep.map j) j (cofRepπ.app E) (cofRepπ.app E') w)
      (attachedMap_weak _ _ _ _ w hQE hQE' hE hE' (q_WOmega E) (q_WOmega E')) ≪≫
    isoOfW (X := B2) (Y := ⟨cofA j, cofA_cof j hj⟩) (cofiberAugmentation j) (cofiberAugmentation_weak j hE hE' hj)

/-! ### Cell attachments along the generating cofibrations -/

section Stage

variable {E : SymmetricSpectrum} (n m : ℕ) (a : (CategoryTheory.Arrow.mk (arrI (n, m))).left ⟶ E)

/-- The cell inclusion `E ⟶ E ⊔ cell`. -/
abbrev cellIncl : E ⟶ pushout (arrI (n, m)) a := pushout.inr _ _

theorem cellIncl_cof : genI.rlp.llp (cellIncl n m a) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout (arrI (n, m)) a).flip (aM_genI n m)

/-- **The quotient of a cell attachment is the cell**: `(E ⊔ cell) / E ≅ C_m`. -/
def stage_quot_iso : cofA (cellIncl n m a) ≅ cellM n m :=
  have st : IsPushout (arrI (n, m)) (a ≫ (0 : E ⟶ (0 : SymmetricSpectrum)))
      (pushout.inl (arrI (n, m)) a ≫ pushout.inl (cellIncl n m a) 0) (pushout.inr (cellIncl n m a) 0) :=
    (IsPushout.of_hasPushout (arrI (n, m)) a).paste_vert (IsPushout.of_hasPushout (cellIncl n m a) 0)
  have st' : IsPushout (aM n m) (0 : _ ⟶ (0 : SymmetricSpectrum))
      (pushout.inl (arrI (n, m)) a ≫ pushout.inl (cellIncl n m a) 0) (pushout.inr (cellIncl n m a) 0) := by
    rw [comp_zero] at st
    exact st
  st'.isoIsPushout _ _ (IsPushout.of_hasPushout (aM n m) 0)

/-- The derived cofiber of a cell attachment along `arrI (n, m)` is the sphere `S(m - n)`. -/
def stage_cell_sphere (hE : IsCof E) : ob (Hom.Kq (qcof (cellIncl n m a))) ≅ hoD.S ((m : ℤ) - n) :=
  have hE' : IsCof (pushout (arrI (n, m)) a) :=
    genI.rlp.llp.comp_mem _ _ hE (cellIncl_cof n m a) |> fun h => by
      change genI.rlp.llp (initial.to _)
      rw [show initial.to (pushout (arrI (n, m)) a) = initial.to E ≫ cellIncl n m a from initial.hom_ext _ _]
      exact h
  qcof_cof_iso (cellIncl n m a) hE hE' (cellIncl_cof n m a) ≪≫
    cofibrantToMonoidalHo.mapIso (cofIso (X := ⟨cofA (cellIncl n m a), cofA_cof _ (cellIncl_cof n m a)⟩)
      (Y := cellC n m) (stage_quot_iso n m a)) ≪≫ cellSph n m

end Stage

/-- **Every actual finite cell spectrum of the canonical filtered presentation is a finite cell spectrum in
cofiber-sequence form.** -/
theorem FiniteStage.isLocCellCx {E : SymmetricSpectrum} (s : FiniteStage E) : IsLocCellCx p E := by
  induction s with
  | nil => exact IsLocCellCx.zero (isZero_zero _ |>.of_iso (HasZeroObject.zeroIsoInitial).symm)
  | @cell E s q a ih =>
    obtain ⟨n, m⟩ := q
    exact IsLocCellCx.cell (cellIncl n m a) _ ⟨stage_cell_sphere n m a s.projectiveCofibrant⟩ ih
  | iso s e ih =>
    exact IsLocCellCx.weq e.hom (MorphismProperty.of_isIso (WJp p) e.hom) ih

end StableAdams.PLocalPicardGroup.InvertibleSpectra
