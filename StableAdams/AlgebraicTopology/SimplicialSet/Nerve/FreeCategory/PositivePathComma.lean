module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import StableAdams.Combinatorics.Quiver.ReducedWalkGroupoid
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.CostructuredArrow
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.OrientedTree
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.PathLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma categories of the positive-path functor are free on the reduced-walk cover

For a quiver `V` and a vertex `z`, the comma category `z ↓ Q` of the positive-path functor
`Q : Path(V) ⥤ RedGpd V` (`RedGpd V` is the reduced-walk groupoid, the localization of
`Path(V)` at all arrows) is equivalent to the path category of the reduced-walk cover
`Cover V z`, an oriented tree:

* `covK z : Paths (Cover V z) ⥤ StructuredArrow z (Q V)`, sending a reduced walk to itself and a
  cover edge to its projection; it is full, faithful and essentially surjective
  (unique path lifting along the cover, `lift_start`);
* **`wcontr_nerve_commaQ`**: every `N(z ↓ Q)` is weakly contractible (tree contractibility);
* **`nerve_Q_weak`**: `N(Q) : N(Path V) → N(RedGpd V)` is a weak equivalence (Theorem A), for `V : Type (w+1)` with arrows in `Type w`.
-/

open CategoryTheory Quiver

universe w v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathCover

section Comma

variable {V : Type u} [Quiver.{v} V] (z : V)

/-- A vertex as an object of `Path(V)`. -/
abbrev toP (x : V) : Paths V := x

/-- A path as a morphism of `Path(V)`. -/
abbrev pHom {a b : V} (p : Path a b) : toP a ⟶ toP b := p

/-- A vertex of the cover as an object of `z ↓ Q`. -/
abbrev kObj (P : Cover V z) : StructuredArrow (toR z) (Q V) :=
  StructuredArrow.mk (Y := toP P.endpt) (⟨P.1.2, P.2⟩ : toR z ⟶ (Q V).obj (toP P.endpt))

lemma kHom_w {P P' : Cover V z} (f : P ⟶ P') :
    (kObj z P).hom ≫ (Q V).map (pHom (a := P.endpt) (b := P'.endpt) (Quiver.Hom.toPath (V := V) ((Cover.proj z).map f))) = (kObj z P').hom := by
  obtain ⟨z', e, rfl⟩ := f
  rfl

/-- The prefunctor `Cover V z ⥤q (z ↓ Q)`. -/
def kPre : Cover V z ⥤q StructuredArrow (toR z) (Q V) where
  obj := kObj z
  map {P P'} f := StructuredArrow.homMk
    (pHom (a := P.endpt) (b := P'.endpt) (Quiver.Hom.toPath (V := V) ((Cover.proj z).map f)))
    (kHom_w z f)

/-- **`Path(Cover V z) ⥤ (z ↓ Q)`**. -/
def covK : Paths (Cover V z) ⥤ StructuredArrow (toR z) (Q V) := Paths.lift (kPre z)

lemma covK_map_right {P P' : Cover V z} (p : Path P P') :
    ((covK z).map p).right = pHom (a := P.endpt) (b := P'.endpt) ((Cover.proj z).mapPath p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((Paths.lift (kPre z)).map (p.cons e)).right = _
    rw [Paths.lift_cons]
    erw [StructuredArrow.comp_right, ih]
    exact Path.comp_toPath_eq_cons _ _

instance covK_faithful : (covK z).Faithful where
  map_injective {P P'} {p p'} h := by
    have hr : ((covK z).map p).right = ((covK z).map p').right := congrArg (fun g => g.right) h
    have hr' := (covK_map_right z (P := P) (P' := P') p).symm.trans
      (hr.trans (covK_map_right z (P := P) (P' := P') p'))
    exact SignedWordHammockColimit.CoverLift.mapPath_inj (fun P => lift_start P) p p' (heq_of_eq hr')

instance covK_full : (covK z).Full where
  map_surjective {P P'} f := by
    obtain ⟨⟨⟨y, w⟩, hw'⟩, pt, hQ, hpt⟩ := SignedWordHammockColimit.CoverLift.star_lift (fun P => lift_start P) P
      (f.right : Path P.endpt P'.endpt)
    change y = P'.endpt at hQ
    subst hQ
    have hpt' := eq_of_heq hpt
    have h1 := StructuredArrow.w ((covK z).map pt)
    have h2 := StructuredArrow.w f
    erw [covK_map_right] at h1
    rw [hpt'] at h1
    have hww : w = P'.1.2 := congrArg Subtype.val (h1.symm.trans h2)
    subst hww
    exact ⟨pt, StructuredArrow.hom_ext _ _ ((covK_map_right z pt).trans hpt')⟩

instance covK_essSurj : (covK z).EssSurj where
  mem_essImage X := ⟨⟨⟨X.right, X.hom.1⟩, X.hom.2⟩, ⟨Iso.refl _⟩⟩

instance covK_isEquivalence : (covK z).IsEquivalence where

end Comma

/-- **The comma categories `z ↓ Q` have weakly contractible nerves.** -/
theorem wcontr_nerve_commaQ (V : Type u) [Quiver.{u} V] (z : V) :
    SignedWordHammockDiagram.ThmA.WContr (nerve (StructuredArrow (toR z) (Q V))) :=
  (GadgetBarConstruction.weak_iff_of_weak_source _
    (SignedWordHammockDiagram.ThmA.nerveMap_weak_of_equivalence (covK z).asEquivalence)).1
      (wcontr_nerve_paths_tree (isOrientedTree (V := V) (x := z)))

/-- **`N(Q) : N(Path V) → N(RedGpd V)` is a weak equivalence** (Theorem A). -/
theorem nerve_Q_weak (V : Type u) [Quiver.{u} V] :
    SSetW.IsWeakEquivalence (nerveMap (Q V)) :=
  SignedWordHammockDiagram.ThmA.theoremA (Q V) fun z => wcontr_nerve_commaQ V z

end StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion
