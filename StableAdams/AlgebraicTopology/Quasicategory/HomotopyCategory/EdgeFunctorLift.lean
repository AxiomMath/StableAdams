module

public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Functors out of the edge-quotient category `h₂X`

For a quasicategory `X` and an ordinary category `D`, an assignment of an object to every vertex and
an arrow to every edge which sends degenerate edges to identities and every triangle
`T(f, g, h)` to an equation `F f ≫ F g = F h` descends to an ordinary functor `h₂X ⥤ D`
(`EdgeFunctorData.lift`), with `(lift F).map (cls e) = F e` (`lift_map_cls`).
-/

open CategoryTheory Simplicial Opposite

universe w w' u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat SSet

/-- **Edge-functor data** on a simplicial set with values in an ordinary category. -/
structure EdgeFunctorData (X : SSet.{u}) (D : Type w') [Category.{w} D] where
  /-- the objects -/
  obj : X _⦋0⦌ → D
  /-- the arrows -/
  map : ∀ {x y : X _⦋0⦌}, X.Edge x y → (obj x ⟶ obj y)
  map_id : ∀ x : X _⦋0⦌, map (SSet.Edge.id x) = 𝟙 _
  map_comp : ∀ {x y z : X _⦋0⦌} {f : X.Edge x y} {g : X.Edge y z} {h : X.Edge x z},
    SSet.Edge.CompStruct f g h → map f ≫ map g = map h

namespace EdgeFunctorData

variable {X : SSet.{u}} [X.Quasicategory] {D : Type w'} [Category.{w} D] (F : EdgeFunctorData X D)

/-- **The induced ordinary functor `h₂X ⥤ D`.** -/
def lift : h2 X ⥤ D where
  obj a := F.obj a.pt
  map {a b} := Quotient.lift (fun e => F.map (SSet.Edge.ofTruncated e)) (fun e e' h => by
    obtain ⟨t⟩ := h
    have := F.map_comp (f := SSet.Edge.ofTruncated e) (g := SSet.Edge.id b.pt)
      (h := SSet.Edge.ofTruncated e') (SSet.Edge.CompStruct.ofTruncated t)
    exact (Category.comp_id _).symm.trans ((congrArg (F.map (SSet.Edge.ofTruncated e) ≫ ·)
      (F.map_id b.pt)).symm.trans this))
  map_id a := F.map_id a.pt
  map_comp {a b c} f g := by
    induction f using Quotient.inductionOn with
    | h f =>
    induction g using Quotient.inductionOn with
    | h g =>
    exact (F.map_comp (f := SSet.Edge.ofTruncated f) (g := SSet.Edge.ofTruncated g)
      (h := SSet.Edge.ofTruncated (Truncated.Edge.comp f g))
      (SSet.Edge.CompStruct.ofTruncated (Truncated.Edge.compStruct f g))).symm

lemma lift_obj (x : X _⦋0⦌) : (F.lift).obj (Truncated.HomotopyCategory₂.mk x) = F.obj x := rfl

lemma lift_map_cls {x y : X _⦋0⦌} (e : X.Edge x y) : (F.lift).map (cls e) = F.map e := rfl

end EdgeFunctorData

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass
