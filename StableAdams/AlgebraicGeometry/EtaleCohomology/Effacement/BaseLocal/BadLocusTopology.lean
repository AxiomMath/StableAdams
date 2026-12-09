/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Sheaves.Stalks
public import StableAdams.Topology.Homotopy.SerreFibration.CubeLifting
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Topological inputs for the base induction over the bad locus

Over the bad locus `{δ = 0}` the Leray rows are analysed through the family restricted to `σ⁻¹{δ = 0}`, viewed as
a curve family over a lower-dimensional base through a finite map `ν : {δ = 0} ⟶ ℂ^{m-1}`. The recursion over
extensions by zero ends in degree zero. Two topological facts are needed:

* **`isSerreFibration_of_comp_covering`**: if `ν ∘ f` is a Serre fibration and `ν` is a covering map, then `f` is
  a Serre fibration. The lift for `ν ∘ f` is a lift for `f`, by uniqueness of lifts through coverings on the
  connected `Iᵐ × I`. Over the sheets of `ν`, the restricted family therefore inherits the Serre property of the
  lower-dimensional family;
* **`section_eq_zero_of_isOpen_support`**: on a preconnected space, a global section with open support and one
  vanishing germ is zero, because the support of a section is always closed.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Serre fibrations descend through covering maps.** -/
theorem isSerreFibration_of_comp_covering {E X B : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace B] (f : C(E, X)) (ν : C(X, B)) (hν : IsCoveringMap ν) (h : IsSerreFibration (ν.comp f)) :
    IsSerreFibration f := by
  intro n g H h0
  obtain ⟨L, hL0, hL⟩ := h n g (ν.comp H) (fun x => by
    change ν (H (x, 0)) = ν (f (g x))
    rw [h0 x])
  refine ⟨L, hL0, ?_⟩
  have hc : ν ∘ (f.comp L) = ν ∘ H := by
    funext y
    exact congrFun (congrArg DFunLike.coe hL) y
  have heq := hν.eq_of_comp_eq (f.comp L).continuous H.continuous hc ((fun _ => 0), 0) (by
    change f (L ((fun _ => 0), 0)) = H ((fun _ => 0), 0)
    rw [hL0, h0])
  ext y
  exact congrFun heq y

variable {X : TopCat.{0}}

/-- **A global section with open support and a vanishing germ is zero on a preconnected space.** -/
theorem section_eq_zero_of_isOpen_support [PreconnectedSpace X] (F : TopCat.Sheaf AddCommGrpCat.{0} X)
    (s : F.obj.obj (op ⊤))
    (hopen : IsOpen {x : X | TopCat.Presheaf.germ F.presheaf ⊤ x trivial s ≠ 0})
    (hz : ∃ z : X, TopCat.Presheaf.germ F.presheaf ⊤ z trivial s = 0) : s = 0 := by
  have hclosed : IsClosed {x : X | TopCat.Presheaf.germ F.presheaf ⊤ x trivial s ≠ 0} := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    have hx0 : TopCat.Presheaf.germ F.presheaf ⊤ x trivial s = TopCat.Presheaf.germ F.presheaf ⊤ x trivial 0 := by
      rw [map_zero]
      simpa using hx
    obtain ⟨W, hxW, i, j, e⟩ := TopCat.Presheaf.germ_eq F.presheaf x (show x ∈ (⊤ : Opens X) from trivial) (show x ∈ (⊤ : Opens X) from trivial) _ _ hx0
    refine ⟨W, fun y hy => ?_, W.isOpen, hxW⟩
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    rw [← TopCat.Presheaf.germ_res_apply F.presheaf i y hy, e, map_zero, map_zero]
  by_cases hne : {x : X | TopCat.Presheaf.germ F.presheaf ⊤ x trivial s ≠ 0}.Nonempty
  · obtain ⟨z, hz⟩ := hz
    have := (IsClopen.eq_univ ⟨hclosed, hopen⟩ hne).symm ▸ Set.mem_univ z
    exact absurd hz this
  · apply TopCat.Presheaf.section_ext F ⊤ s 0
    intro x _
    rw [map_zero]
    by_contra h
    exact hne ⟨x, h⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
