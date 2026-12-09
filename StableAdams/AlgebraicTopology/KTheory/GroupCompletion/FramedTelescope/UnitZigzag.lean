module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeUnit
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.HomologyComparison
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict unit `unitΓ` at level one, through the geometric zigzag

The level-one zigzags

  `KGeom(𝟏) ≅ ∐ singBar U(n) ← ∐ W_n → Sing M`   (`levelOneZigzag`, `kgeomOneIso`, `rightM`)
  `sGamma(𝟏) ≅ B_sing S⁻¹𝒰 ← B_sing 𝒯fr → Sing T`   (`oneSingIso`, `frForget ⋙ telValF`, `frTelMap`)

Two squares compare them, over the strict unit `unitΓ` at `𝟏`:

* **`unitOne_square`**: `kgeomOneIso ≫ sigmaU ≫ B_sing(stageF 0) = unitΓ(𝟏) ≫ oneSingIso`
  (`unitΓ_one_square`);
* **`frStageSig_zigzag`**:
  `frStageSig k ≫ B_sing(𝒯fr → S⁻¹𝒰) = leftSig ≫ sigmaU ≫ B_sing(stageF k)`;
* **`rank_frZigzag`**: on objects the virtual rank of the telescope point is the rank `m − n` of the
  image in `S⁻¹𝒰`; **`rank_frStage`**: at the framed stage `frStage k n` it is `n − k`.
-/

noncomputable section

open CategoryTheory Limits Topology StableAdams.SectionedFibrationClassification Simplicial StableAdams.ConnectiveComplexKTheory.Graded StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

theorem unitOne_square : kgeomOneIso.hom ≫ sigmaU ≫ (stageF 0).singNerveMap =
    unitOne ≫ (oneSingIso sContPermCat).hom := by
  rw [unitΓ_one_square]
  change ((oneSingIso uContPermCat).hom ≫ sigmaUIso.inv) ≫ sigmaUIso.hom ≫ (stageF 0).singNerveMap = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]

theorem frStageSig_zigzag (k : ℕ) :
    frStageSig k ≫ (frForget.comp telValF).singNerveMap = leftSig ≫ sigmaU ≫ (stageF k).singNerveMap := by
  rw [ContArrowFunctor.singNerveMap_comp, ← Category.assoc, frStageSig_forget, Category.assoc, Category.assoc,
    ← ContArrowFunctor.singNerveMap_comp, stageT_comp]

/-- **The rank along the zigzag**: the virtual rank of the telescope point of a framed object is the rank of its
image in `S⁻¹𝒰`. -/
theorem rank_frZigzag (x : frCat.Ob) : vrank (telPt (show FrOb from x)) =
    sRho (show ℕ × ℕ from (frForget.comp telValF).obMap x) := rfl

theorem rank_frStage (k n : ℕ) (V : (frameAction n).actionCat.Ob) :
    vrank (telPt (show FrOb from (frStage k n).obMap V)) = (n : ℤ) - (0 + k : ℕ) := rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
