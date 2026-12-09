module

public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import StableAdams.Topology.CWComplex.HomotopyExtension.Point
import StableAdams.Topology.CWComplex.Classical.ZeroCellRefinement
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv

@[expose] public section

/-!
# Zero-cell vertex models of well-pointed spaces of CW type

The model is obtained by choosing a homotopy equivalence `e : X ≃ C`, refining the CW structure
of `C` so that `e x₀` is a `0`-cell, and moving the homotopy inverse along the homotopy extension
property of `{e x₀} ⊂ C` so that it becomes based.
-/

open Set Topology unitInterval StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope

universe u

namespace StableAdams.ArithmeticFractureSquare.CWHEP

/-- A homotopy inverse `g : C → X` with `g c` joined to `x₀` is homotopic to a map sending
`c` to `x₀`, provided `{c} ⊂ C` has the homotopy extension property. -/
theorem exists_homotopic_based_of_hasHEP {X : Type u} {C : Type u} [TopologicalSpace X]
    [TopologicalSpace C] {c : C} (hc : HasHEP.{u} (NDR.incl ({c} : Set C))) (g : C(C, X))
    {x₀ : X} (γ : Path (g c) x₀) : ∃ g' : C(C, X), g'.Homotopic g ∧ g' c = x₀ := by
  let H : C(({c} : Set C) × I, X) := ⟨fun p => γ p.2, γ.continuous.comp continuous_snd⟩
  have hH : ∀ a, H (a, 0) = g (NDR.incl ({c} : Set C) a) := by
    rintro ⟨a, ha⟩
    rw [mem_singleton_iff] at ha
    subst ha
    simp [H, NDR.incl]
  obtain ⟨G, hG0, hGc⟩ := hc X g H hH
  refine ⟨⟨fun b => G (b, 1), by fun_prop⟩, ⟨?_⟩, ?_⟩
  · exact
      { toFun := fun p => G (p.2, σ p.1)
        continuous_toFun := by fun_prop
        map_zero_left := fun b => by simp
        map_one_left := fun b => by simp [hG0] }
  · exact (hGc ⟨c, rfl⟩ 1).trans γ.target

/-- If `{x₀} ⊂ X` is closed with the homotopy
extension property and `X` has the homotopy type of a Hausdorff CW complex, then there is a CW
complex `C` in a Hausdorff space whose basepoint `c` is a `0`-cell of the given structure `S`,
together with a based homotopy equivalence `(C, c) → (X, x₀)`. -/
theorem well_pointed_cw_zero_vertex_model {X : Type u} [TopologicalSpace X] {x₀ : X}
    (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hXc : HasCWType X) :
    ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : T2Space Z) (C : Set Z) (S : CWComplex C)
      (c : C) (j : S.cell 0), S.map 0 j ![] = c ∧ Nonempty (BasedHomotopyEquiv C X c x₀) := by
  obtain ⟨Z, _, _, C, S, ⟨e⟩⟩ := hXc
  set c : C := e.toFun x₀ with hc
  obtain ⟨S', ⟨j, hj⟩, -⟩ := cw_arbitrary_point_zero_cell_refinement S c.2
  have hcHEP : IsClosedHEP.{u} ({c} : Set C) := isClosedHEP_singleton_cw.{u, u} c
  obtain ⟨L⟩ := e.left_inv
  let γ : Path (e.invFun c) x₀ :=
    { toFun := fun t => L (t, x₀)
      continuous_toFun := by fun_prop
      source' := by simp [hc]
      target' := by simp }
  obtain ⟨g', hg', hg'c⟩ := exists_homotopic_based_of_hasHEP hcHEP.2 e.invFun γ
  obtain ⟨e', he'⟩ := exists_homotopyEquiv_of_homotopic e.symm g' hg'.symm
  obtain ⟨b, -⟩ := exists_basedHomotopyEquiv_of_homotopyEquiv hcHEP hX g' hg'c e' he'
  exact ⟨Z, inferInstance, inferInstance, C, S', c, j, hj, ⟨b⟩⟩

end StableAdams.ArithmeticFractureSquare.CWHEP
