module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.SingularColimit
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.Zigzag
public import StableAdams.AlgebraicTopology.KTheory.Connective.OrthogonalProjectionLevelOne
public import StableAdams.AlgebraicTopology.KTheory.Telescope.TrivialPlane
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of the geometric unit: `BGL^top(ℂ)(𝟏)` to the telescope

The explicit zigzag of Kan–Quillen weak equivalences and isomorphisms, ending with the unit `j` of the telescope:

`BGL^top(ℂ)(𝟏) ≅ ∐ₙ singBar GL_n ← ∐ₙ singBar U(n) ← ∐ₙ W_n → ∐ₙ Sing G∞(n) ≅ Sing M →^{Sing j} Sing T`

* `sigTel : ∐ₙ Sing G∞(n) ⟶ Sing T`, the tagged-union isomorphism `sigmaSing` followed by `Sing j`, which is the
  zeroth leg of the colimit cocone `telCocone` (`Sing T = colim(Sing M →^{+[ℂ]} ⋯)`);
* **`bglTelZigzag`**: the record of the zigzag (`bglOneIso`, `unitaryBarComparison`, `leftSig`, `rightSig`) together with
  `telCoconeIsColimit`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **`∐ₙ Sing G∞(n) → Sing T`**: the tagged union followed by the unit `j = stgT 0`. -/
def sigTel : sigmaSSet (fun n => TopCat.toSSet.obj (TopCat.of (Ginf n))) ⟶ TopCat.toSSet.obj (TopCat.of Tel) :=
  sigmaSing (fun n => TopCat.of (Ginf n)) ≫ telCocone.ι.app 0

theorem sigTel_equiv (K : SimplexCategoryᵒᵖ) (n : ℕ) (x : (TopCat.toSSet.obj (TopCat.of (Ginf n))).obj K)
    (t : stdSimplex ℝ (Fin (K.unop.len + 1))) :
    (TopCat.of Tel).toSSetObjEquivSet K (sigTel.app K ⟨n, x⟩) t = jT ⟨n, (TopCat.of (Ginf n)).toSSetObjEquivSet K x t⟩ := rfl

/-- **The transported unit**: the full zigzag from `BGL^top(ℂ)(𝟏)` to `Sing T`, whose last leg is the colimit leg. -/
theorem bglTelZigzag :
    Nonempty (PtSSet.toSSet.obj (BGLnat.obj.obj (FinPt.of 1)) ≅ sigmaSSet (fun n => singBar (MatrixUnits n))) ∧
      SSetW.IsWeakEquivalence (sigmaMap unitaryBarComparison) ∧ SSetW.IsWeakEquivalence leftSig ∧
      SSetW.IsWeakEquivalence rightSig ∧ IsIso (sigmaSing (fun n => TopCat.of (Ginf n))) ∧
      sigTel = sigmaSing (fun n => TopCat.of (Ginf n)) ≫ telCocone.ι.app 0 ∧ Nonempty (IsColimit telCocone) :=
  ⟨⟨bglOneIso⟩, isWeakEquivalence_sigmaMap' _ isWeakEquivalence_sigma_unitaryBarComparison,
    (levelOneZigzag).2.1, (levelOneZigzag).2.2.1, inferInstance, rfl, ⟨telCoconeIsColimit⟩⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
