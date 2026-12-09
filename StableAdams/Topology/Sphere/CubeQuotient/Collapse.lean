module

public import Mathlib.Algebra.Group.End
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open Set Topology OnePoint

namespace StableAdams.CubeQuotientSphere

variable {X : Type*}

def collapse (s : Set X) (x : X) : OnePoint ↥(sᶜ) := by
  classical
  exact if h : x ∈ s then ∞ else (⟨x, h⟩ : ↥(sᶜ))

theorem collapse_mem (s : Set X) {x : X} (hx : x ∈ s) : collapse s x = ∞ := by
  simp [collapse, hx]

theorem collapse_not_mem (s : Set X) {x : X} (hx : x ∉ s) :
    collapse s x = (⟨x, hx⟩ : ↥(sᶜ)) := by simp [collapse, hx]

theorem collapse_eq_iff (s : Set X) (x y : X) :
    collapse s x = collapse s y ↔ x = y ∨ (x ∈ s ∧ y ∈ s) := by
  by_cases hx : x ∈ s <;> by_cases hy : y ∈ s <;> simp [collapse, hx, hy]
  · exact fun h ↦ hy (h ▸ hx)
  · exact fun h ↦ hx (h.symm ▸ hy)

variable [TopologicalSpace X]

theorem continuous_collapse [T2Space X] {s : Set X} (hs : IsClosed s) :
    Continuous (collapse s) := by
  classical
  rw [continuous_def]
  intro t ht
  by_cases hinf : (∞ : OnePoint ↥(sᶜ)) ∈ t
  · have hc := ((OnePoint.isOpen_def).mp ht).1 hinf
    have he : collapse s ⁻¹' t =
        (Subtype.val '' (((↑) : ↥(sᶜ) → OnePoint ↥(sᶜ)) ⁻¹' t)ᶜ)ᶜ := by
      ext x
      by_cases hx : x ∈ s
      · simp [collapse, hx, hinf, Set.mem_image, Subtype.exists]
      · simp [collapse, hx, Set.mem_image, Subtype.exists]
    rw [he]
    exact (hc.image continuous_subtype_val).isClosed.isOpen_compl
  · have he : collapse s ⁻¹' t =
        Subtype.val '' (((↑) : ↥(sᶜ) → OnePoint ↥(sᶜ)) ⁻¹' t) := by
      ext x
      by_cases hx : x ∈ s
      · simp [collapse, hx, hinf, Set.mem_image, Subtype.exists]
      · simp [collapse, hx, Set.mem_image, Subtype.exists]
    rw [he]
    exact hs.isOpen_compl.isOpenMap_subtype_val _ ((OnePoint.isOpen_def).mp ht).2

variable (s : Set X) (r : Setoid X)
  (hr : ∀ x y, r x y ↔ x = y ∨ (x ∈ s ∧ y ∈ s))

def quotientCollapse : Quotient r → OnePoint ↥(sᶜ) :=
  Quotient.lift (collapse s) fun x y h ↦ (collapse_eq_iff s x y).mpr ((hr x y).mp h)

theorem quotientCollapse_mk (x : X) :
    quotientCollapse s r hr (Quotient.mk r x) = collapse s x := rfl

theorem quotientCollapse_injective : Function.Injective (quotientCollapse s r hr) := by
  intro a b
  induction a using Quotient.inductionOn with | h x => ?_
  induction b using Quotient.inductionOn with | h y => ?_
  intro h
  exact Quotient.sound ((hr x y).mpr ((collapse_eq_iff s x y).mp h))

theorem quotientCollapse_surjective (hne : s.Nonempty) :
    Function.Surjective (quotientCollapse s r hr) := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
      obtain ⟨x, hx⟩ := hne
      exact ⟨Quotient.mk r x, collapse_mem s hx⟩
  | coe x => exact ⟨Quotient.mk r x.1, collapse_not_mem s x.2⟩

theorem continuous_quotientCollapse [T2Space X] (hs : IsClosed s) :
    Continuous (quotientCollapse s r hr) :=
  continuous_quot_lift _ (continuous_collapse hs)

def quotientCollapseHomeomorph [T2Space X] [CompactSpace X]
    (hs : IsClosed s) (hne : s.Nonempty) : Quotient r ≃ₜ OnePoint ↥(sᶜ) := by
  letI : LocallyCompactSpace ↥(sᶜ) := hs.isOpen_compl.locallyCompactSpace
  let e := Equiv.ofBijective (quotientCollapse s r hr)
    ⟨quotientCollapse_injective s r hr, quotientCollapse_surjective s r hr hne⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e) (continuous_quotientCollapse s r hr hs)

theorem quotientCollapseHomeomorph_mk [T2Space X] [CompactSpace X]
    (hs : IsClosed s) (hne : s.Nonempty) (x : X) :
    quotientCollapseHomeomorph s r hr hs hne (Quotient.mk r x) = collapse s x := rfl

end StableAdams.CubeQuotientSphere
