module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Presentable.Type
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.FilteredColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
import StableAdams.CategoryTheory.Limits.Preserves.ColimitOfFunctors
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A horn-filling Kan replacement commuting with filtered colimits

* `hornPiece k X = ∐_{Λ_k ⟶ X} Λ_k`, `simpPiece k X = ∐_{Λ_k ⟶ X} Δ_k`, the coproducts `fA = ∐_k hornPiece k`,
  `fB = ∐_k simpPiece k` (in `SSet ⥤ SSet`), the evaluation `fa : fA ⟶ 𝟭` and the horn inclusions
  `fb : fA ⟶ fB`;
* the step functor `fillS = pushout fa fb` with unit `fillσ : 𝟭 ⟶ fillS` (all horns of `X` filled once);
* the iterates `iterS n` (`iterS (n+1) = iterS n ⋙ fillS`), the tower `fillTower`, and the Kan replacement
  `fillR = colim_n iterS n` with unit `fillη : 𝟭 ⟶ fillR`;
* **`fillR_preservesFiltered`**: `fillR` preserves colimits of every small filtered shape (horns are finite).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.KQFiltered

/-- Horn indices `(n, i)`, `Λ[n+1, i]`. -/
abbrev HornIdx : Type := Σ n : ℕ, Fin (n + 2)

noncomputable abbrev hornK (k : HornIdx) : SSet.{0} := (Λ[k.1 + 1, k.2] : SSet.{0})
noncomputable abbrev simpK (k : HornIdx) : SSet.{0} := Δ[k.1 + 1]
noncomputable abbrev hornι (k : HornIdx) : hornK k ⟶ simpK k := (SSet.horn.{0} (k.1 + 1) k.2).ι

/-- `X ↦ ∐_{Λ_k ⟶ X} Λ_k`. -/
noncomputable def hornPiece (k : HornIdx) : SSet.{0} ⥤ SSet.{0} :=
  coyoneda.obj (op (hornK k)) ⋙ sigmaConst.obj (hornK k)

/-- `X ↦ ∐_{Λ_k ⟶ X} Δ_k`. -/
noncomputable def simpPiece (k : HornIdx) : SSet.{0} ⥤ SSet.{0} :=
  coyoneda.obj (op (hornK k)) ⋙ sigmaConst.obj (simpK k)

noncomputable def pieceι (k : HornIdx) : hornPiece k ⟶ simpPiece k :=
  Functor.whiskerLeft (coyoneda.obj (op (hornK k))) (sigmaConst.map (hornι k))

/-- The evaluation `∐_{s : Λ_k ⟶ X} Λ_k ⟶ X`. -/
noncomputable def pieceEv (k : HornIdx) : hornPiece k ⟶ 𝟭 SSet.{0} where
  app X := Sigma.desc (fun s : (hornK k ⟶ X) => s)
  naturality X Y g := by
    apply Sigma.hom_ext
    intro s
    simp [hornPiece]

noncomputable def fA : SSet.{0} ⥤ SSet.{0} := ∐ hornPiece
noncomputable def fB : SSet.{0} ⥤ SSet.{0} := ∐ simpPiece
noncomputable def fa : fA ⟶ 𝟭 SSet.{0} := Sigma.desc pieceEv
noncomputable def fb : fA ⟶ fB := Limits.Sigma.map pieceι

/-- The horn-filling step. -/
noncomputable def fillS : SSet.{0} ⥤ SSet.{0} := pushout fa fb
noncomputable def fillσ : 𝟭 SSet.{0} ⟶ fillS := pushout.inl fa fb
noncomputable def fillτ : fB ⟶ fillS := pushout.inr fa fb

/-- The iterates, `iterS (n+1) = iterS n ⋙ fillS`. -/
noncomputable def iterS (n : ℕ) : SSet.{0} ⥤ SSet.{0} :=
  match n with
  | 0 => 𝟭 SSet.{0}
  | m + 1 => iterS m ⋙ fillS

/-- The tower `𝟭 ⟶ fillS ⟶ fillS² ⟶ ⋯`. -/
noncomputable def fillTower : ℕ ⥤ (SSet.{0} ⥤ SSet.{0}) :=
  Functor.ofSequence (fun n => (Functor.whiskerLeft (iterS n) fillσ : iterS n ⟶ iterS (n + 1)))

/-- The Kan replacement. -/
noncomputable def fillR : SSet.{0} ⥤ SSet.{0} := colimit fillTower
noncomputable def fillη : 𝟭 SSet.{0} ⟶ fillR := colimit.ι fillTower 0

section Preserve

variable (J : Type) [SmallCategory J] [IsFiltered J]

instance hornPiece_preserves (k : HornIdx) : PreservesColimitsOfShape J (hornPiece k) := by
  have := (sigmaConstAdj.{0} (hornK k)).leftAdjoint_preservesColimits
  dsimp [hornPiece]; infer_instance

instance simpPiece_preserves (k : HornIdx) : PreservesColimitsOfShape J (simpPiece k) := by
  have := (sigmaConstAdj.{0} (simpK k)).leftAdjoint_preservesColimits
  dsimp [simpPiece]; infer_instance

instance fA_preserves : PreservesColimitsOfShape J fA :=
  preservesColimitsOfShape_colimit (Discrete.functor hornPiece) J fun k => hornPiece_preserves J k.as

instance fB_preserves : PreservesColimitsOfShape J fB :=
  preservesColimitsOfShape_colimit (Discrete.functor simpPiece) J fun k => simpPiece_preserves J k.as

instance fillS_preserves : PreservesColimitsOfShape J fillS :=
  preservesColimitsOfShape_colimit (span fa fb) J fun k => by
    rcases k with _ | _ | _
    · exact fA_preserves J
    · exact (inferInstance : PreservesColimitsOfShape J (𝟭 SSet.{0}))
    · exact fB_preserves J

instance iterS_preserves (n : ℕ) : PreservesColimitsOfShape J (iterS n) := by
  induction n with
  | zero => exact (inferInstance : PreservesColimitsOfShape J (𝟭 SSet.{0}))
  | succ m ih =>
    change PreservesColimitsOfShape J (iterS m ⋙ fillS)
    infer_instance

/-- **The Kan replacement preserves filtered colimits.** -/
instance fillR_preservesFiltered : PreservesColimitsOfShape J fillR :=
  preservesColimitsOfShape_colimit fillTower J fun n => by
    exact iterS_preserves J n

end Preserve

end StableAdams.ConnectiveComplexKTheory.KQFiltered
