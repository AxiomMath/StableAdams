module

public import StableAdams.Topology.Sheaves.Leray.R1Germ
public import StableAdams.Topology.Sheaves.Leray.ShiftCurveFamily
public import StableAdams.Topology.Sheaves.DirectImage.ProperFiniteFibers

@[expose] public section

/-!
# Zero criteria for sections and sheaves of abelian groups

A section of an abelian sheaf on a space that vanishes near every point is zero
(`section_zero_of_locally_zero`), and an abelian sheaf all of whose sections are zero is a zero object
(`isZero_of_sections_zero`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

universe u

/-- A section of a sheaf that vanishes near every point is zero. -/
theorem section_zero_of_locally_zero {Y : TopCat.{u}} (F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
    (W : Opens Y) (r : F.obj.obj (op W))
    (h : ∀ y ∈ W, ∃ (W' : Opens Y) (i : W' ⟶ W), y ∈ W' ∧ F.obj.map i.op r = 0) : r = 0 := by
  choose V i hyV hV using h
  let ι : Type u := W
  apply TopCat.Sheaf.eq_of_locally_eq' (F := (F : TopCat.Sheaf AddCommGrpCat.{u} Y)) (fun y : ι => V y.1 y.2) W
    (fun y => i y.1 y.2) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hyV x hx⟩)
  intro y
  rw [hV y.1 y.2, map_zero]

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (k : Type u) [Field k] (hX : OpensParaNormal X)

lemma isZero_of_sections_zero {Y : TopCat.{u}} {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}}
    (h : ∀ (W : Opens Y) (r : F.obj.obj (op W)), r = 0) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  ext W r
  exact (h W.unop r).trans (h W.unop _).symm

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
