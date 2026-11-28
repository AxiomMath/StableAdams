module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.Presentation
public import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open CategoryTheory Limits Opposite Simplicial
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

namespace StableAdams.FiniteCellSpectra
namespace Replacement
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E : SymmetricSpectrum}

abbrev step (X : Over E) : Over E := Over.mk (SmallObject.πFunctorObj arrI X.hom)

def stepMap (X : Over E) : X ⟶ step X :=
  Over.homMk (SmallObject.ιFunctorObj arrI X.hom) (SmallObject.ιFunctorObj_πFunctorObj arrI _)

def sequenceObj (E : SymmetricSpectrum) : ℕ → Over E
| 0 => Over.mk (initial.to E)
| n + 1 => step (sequenceObj E n)

def sequenceMap (E : SymmetricSpectrum) (n : ℕ) :
    sequenceObj E n ⟶ sequenceObj E (n + 1) := stepMap (sequenceObj E n)

def sequence (E : SymmetricSpectrum) : ℕ ⥤ Over E := Functor.ofSequence (sequenceMap E)
def diagram (E : SymmetricSpectrum) : ℕ ⥤ SymmetricSpectrum := sequence E ⋙ Over.forget E

def projectionCocone (E : SymmetricSpectrum) : Cocone (diagram E) where
  pt := E
  ι :=
    { app := fun n => (sequenceObj E n).hom
      naturality := fun n m u => by
        change ((sequence E).map u).left ≫ _ = _ ≫ 𝟙 _
        rw [Category.comp_id]
        exact Over.w ((sequence E).map u) }

abbrev obj (E : SymmetricSpectrum) : SymmetricSpectrum := colimit (diagram E)
def projection (E : SymmetricSpectrum) : obj E ⟶ E :=
  colimit.desc (diagram E) (projectionCocone E)

@[simp, reassoc] theorem stage_projection (E : SymmetricSpectrum) (n : ℕ) :
    colimit.ι (diagram E) n ≫ projection E = (sequenceObj E n).hom :=
  colimit.ι_desc _ _

theorem successor_map (E : SymmetricSpectrum) (n : ℕ) :
    (diagram E).map (homOfLE (Nat.le_add_right n 1)) =
      SmallObject.ιFunctorObj arrI (sequenceObj E n).hom := by
  change ((Functor.ofSequence (sequenceMap E)).map _).left = _
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def stepPresentation (X : Over E) (h : Presentation X.left) : Presentation (step X).left :=
  (h.attach (fun i : SmallObject.FunctorObjIndex arrI X.hom => i.i)
    (fun i => i.t)).ofIso (pushoutSymmetry _ _)

def stagePresentation (E : SymmetricSpectrum) : ∀ n, Presentation (sequenceObj E n).left
| 0 => Presentation.ofFinite FiniteStage.nil
| n + 1 => stepPresentation (sequenceObj E n) (stagePresentation E n)

def presentation (E : SymmetricSpectrum) : Presentation (obj E) :=
  Presentation.filteredColimit (diagram E) (colimit.cocone (diagram E))
    (colimit.isColimit (diagram E)) (stagePresentation E)

theorem lift (E : SymmetricSpectrum) (p : ℕ × ℕ)
    (t : (Arrow.mk (arrI p)).left ⟶ obj E) (b : (Arrow.mk (arrI p)).right ⟶ E)
    (sq : CommSq t (arrI p) (projection E) b) :
    ∃ (l : (Arrow.mk (arrI p)).right ⟶ obj E),
      arrI p ≫ l = t ∧ l ≫ projection E = b := by
  obtain ⟨n, a, ha⟩ := attaching_map_factor (colimit.isColimit (diagram E)) p t
  change a ≫ colimit.ι (diagram E) n = t at ha
  have sq' : CommSq a (arrI p) (sequenceObj E n).hom b := ⟨by
    rw [← stage_projection E n, ← Category.assoc, ha]
    exact sq.w⟩
  obtain ⟨l, hl, hr⟩ := SmallObject.ιFunctorObj_extension arrI a b sq'
  refine ⟨l ≫ colimit.ι (diagram E) (n + 1), ?_, ?_⟩
  · rw [← Category.assoc, hl, Category.assoc]
    erw [← successor_map E n, colimit.w, ha]
  · rw [Category.assoc, stage_projection]
    exact hr

theorem hasLiftingProperty (E : SymmetricSpectrum) (p : ℕ × ℕ) :
    HasLiftingProperty (arrI p) (projection E) where
  sq_hasLift := fun {t} {b} sq => by
    obtain ⟨l, hl, hr⟩ := lift E p t b sq
    exact ⟨⟨⟨l, hl, hr⟩⟩⟩

theorem rlp (E : SymmetricSpectrum) : genI.rlp (projection E) := by
  intro X Y f hf
  cases hf with
  | mk p => exact hasLiftingProperty E p

end
end Replacement
end StableAdams.FiniteCellSpectra
