module

public import StableAdams.Topology.CWComplex.Abstract.SequentialColimit
public import Mathlib.Topology.CWComplex.Abstract.Basic
import StableAdams.Topology.CWComplex.Abstract.DiskAttachment

@[expose] public section

/-!
# Topology of categorical relative CW complexes, without separation axioms

For any morphism `f : X ⟶ Y` in `TopCat.{u}` with a categorical relative CW structure
`c : TopCat.RelativeCWComplex f` (Mathlib's dimension-indexed tower of pushouts of disk families
along their boundaries, with `Y` the colimit), and with **no** assumption on `X`:

* `f` is a closed embedding with the HEP into every universe, and its range is a closed HEP
  subspace;
* `Y` is compactly generated if `X` is, Hausdorff if `X` is, and (compactly generated) weak
  Hausdorff if `X` is compactly generated weak Hausdorff;
* every skeleton inclusion and every step map is a closed embedding, and `Y` has the weak final
  topology of its skeleta; compact subsets lie in a skeleton.

The proof identifies each step with a concrete `DiskAttach` and the
colimit with the concrete sequential colimit `Colim`, then applies
the no-separation sequential-attachment theorems.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Set
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-- Weak Hausdorffness transports along homeomorphisms. -/
theorem isWeakHausdorff_of_homeomorph {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    (e : P ≃ₜ Q) (hP : IsWeakHausdorff P) : IsWeakHausdorff Q := by
  intro K g
  have h := hP K ((e.symm : C(Q, P)).comp g)
  have h3 : range g = e.symm ⁻¹' range ((e.symm : C(Q, P)).comp g) := by
    rw [ContinuousMap.coe_comp, range_comp]; exact (e.symm.preimage_image _).symm
  rw [h3]
  exact h.preimage e.symm.continuous

section RelCW

variable {X Y : TopCat.{u}} {f : X ⟶ Y} (c : TopCat.RelativeCWComplex f)
include c

/-- Each step of the skeletal tower is a compactly generated disk attachment step. -/
theorem isCGAttachStep_stepMap (n : ℕ) : IsCGAttachStep.{u, 0} (stepMap c.F n) :=
  isCGAttachStep_of_attachCells (c.attachCells n (not_isMax n))

theorem isAttachStep_stepMap (n : ℕ) : IsAttachStep.{u, 0} (stepMap c.F n) :=
  (isCGAttachStep_stepMap c n).isAttachStep

/-- `Y` is the concrete sequential colimit of the skeleta. -/
def apexHomeo : Colim (stepMap c.F) ≃ₜ Y := colimHomeo c.isColimit

theorem apexHomeo_stage (n : ℕ) (z : c.F.obj n) :
    apexHomeo c (stage (stepMap c.F) n z) = c.incl.app n z := rfl

/-- The bottom skeleton is `X`. -/
def botHomeo : c.F.obj 0 ≃ₜ X := TopCat.homeoOfIso c.isoBot

theorem f_eq (x : X) :
    f x = apexHomeo c (stage (stepMap c.F) 0 ((botHomeo c).symm x)) := by
  rw [apexHomeo_stage, ← ConcreteCategory.congr_hom c.fac x]
  rfl

theorem hom_eq : f.hom = ((apexHomeo c : C(Colim (stepMap c.F), Y)).comp
    (stage (stepMap c.F) 0)).comp ((botHomeo c).symm : C(X, c.F.obj 0)) := by
  ext x
  exact f_eq c x

theorem coe_eq : (f : X → Y) = ⇑(((apexHomeo c : C(Colim (stepMap c.F), Y)).comp
    (stage (stepMap c.F) 0)).comp ((botHomeo c).symm : C(X, c.F.obj 0))) :=
  funext (f_eq c)

theorem coe_incl_eq (n : ℕ) : (c.incl.app n : c.F.obj n → Y) =
    ⇑((apexHomeo c : C(Colim (stepMap c.F), Y)).comp (stage (stepMap c.F) n)) :=
  funext fun z => (apexHomeo_stage c n z).symm

/-- **(A1)** `f` is a closed embedding. -/
theorem isClosedEmbedding : IsClosedEmbedding f := by
  have h := (cw_closed_sequential_attachment_topology.{u, 0, u} (stepMap c.F)
    (isAttachStep_stepMap c)).1 0
  rw [coe_eq c]
  exact ((apexHomeo c).isClosedEmbedding.comp h.1).comp (botHomeo c).symm.isClosedEmbedding

/-- **(A2)** `f` has the HEP, for every target universe. -/
theorem hasHEP : HasHEP.{w} f.hom := by
  have h := (cw_closed_sequential_attachment_topology.{u, 0, w} (stepMap c.F)
    (isAttachStep_stepMap c)).1 0
  rw [hom_eq c]
  exact HasHEP.comp' (hasHEP_homeomorph (botHomeo c).symm)
    (HasHEP.comp' h.2 (hasHEP_homeomorph (apexHomeo c)))

/-- **(A2')** The range of `f` is a closed HEP subspace. -/
theorem isClosedHEP_range : IsClosedHEP.{w} (range f) :=
  ⟨(isClosedEmbedding c).isClosed_range, hasHEP_incl_range_seq f.hom (hasHEP.{u, w} c)⟩

/-- **(A3)** `Y` is compactly generated when `X` is. -/
theorem uCompactlyGeneratedSpace [UCompactlyGeneratedSpace.{u} X] :
    UCompactlyGeneratedSpace.{u} Y := by
  have : UCompactlyGeneratedSpace.{u} (c.F.obj 0) :=
    uCompactlyGeneratedSpace_of_coinduced (botHomeo c).symm.continuous
      (botHomeo c).symm.isQuotientMap.eq_coinduced
  have := (cw_closed_sequential_attachment_cgwh.{u, 0} (stepMap c.F)
    (isCGAttachStep_stepMap c)).1
  exact uCompactlyGeneratedSpace_of_coinduced (apexHomeo c).continuous
    (apexHomeo c).isQuotientMap.eq_coinduced

/-- **(A4)** `Y` is Hausdorff when `X` is. -/
theorem t2Space [T2Space X] : T2Space Y := by
  have : T2Space (c.F.obj 0) := (botHomeo c).isEmbedding.t2Space
  have := (cw_closed_sequential_attachment_topology.{u, 0, u} (stepMap c.F)
    (isAttachStep_stepMap c)).2.2.2.1 this
  exact (apexHomeo c).symm.isEmbedding.t2Space

/-- **(A5)** `Y` is compactly generated weak Hausdorff when `X` is. -/
theorem isWeakHausdorff [UCompactlyGeneratedSpace.{u} X] (hX : IsWeakHausdorff X) :
    IsWeakHausdorff Y := by
  have : UCompactlyGeneratedSpace.{u} (c.F.obj 0) :=
    uCompactlyGeneratedSpace_of_coinduced (botHomeo c).symm.continuous
      (botHomeo c).symm.isQuotientMap.eq_coinduced
  have h := (cw_closed_sequential_attachment_cgwh.{u, 0} (stepMap c.F)
    (isCGAttachStep_stepMap c)).2 (isWeakHausdorff_of_homeomorph (botHomeo c).symm hX)
  exact isWeakHausdorff_of_homeomorph (apexHomeo c) h

/-- **(A6)** Every step map of the skeletal tower is a closed embedding. -/
theorem isClosedEmbedding_step (n : ℕ) :
    IsClosedEmbedding (c.F.map (homOfLE (Nat.le_succ n))) :=
  (isAttachStep_stepMap c n).props.1

/-- **(A6)** Every skeleton inclusion `F n ⟶ Y` is a closed embedding. -/
theorem isClosedEmbedding_incl (n : ℕ) : IsClosedEmbedding (c.incl.app n) := by
  have h := (cw_closed_sequential_attachment_topology.{u, 0, u} (stepMap c.F)
    (isAttachStep_stepMap c)).1 n
  rw [coe_incl_eq c]
  exact (apexHomeo c).isClosedEmbedding.comp h.1

/-- **(A6)** `Y` carries the weak final topology of its skeleta. -/
theorem isClosed_iff (T : Set Y) : IsClosed T ↔ ∀ n, IsClosed (c.incl.app n ⁻¹' T) := by
  rw [← (apexHomeo c).isClosed_preimage, isClosed_colim_iff]
  rfl

end RelCW

/-- **Topology of categorical relative CW complexes (no separation on `X`).** For any
`f : X ⟶ Y` in `TopCat.{u}` with a categorical relative CW structure:
1. (A1) `f` is a closed embedding;
2. (A2) `f` has the HEP into spaces of universe `w`, and its range is a closed HEP subspace;
3. (A3) `Y` is compactly generated when `X` is;
4. (A4) `Y` is Hausdorff when `X` is;
5. (A5) `Y` is weak Hausdorff when `X` is compactly generated weak Hausdorff;
6. (A6) skeleton inclusions and step maps are closed embeddings, and a subset of `Y` is closed
   iff its preimage in every skeleton is closed. -/
theorem relativeCW_topology {X Y : TopCat.{u}} (f : X ⟶ Y) (c : TopCat.RelativeCWComplex f) :
    IsClosedEmbedding f ∧
    (HasHEP.{w} f.hom ∧ IsClosedHEP.{w} (range f)) ∧
    (UCompactlyGeneratedSpace.{u} X → UCompactlyGeneratedSpace.{u} Y) ∧
    (T2Space X → T2Space Y) ∧
    (UCompactlyGeneratedSpace.{u} X → IsWeakHausdorff X → IsWeakHausdorff Y) ∧
    ((∀ n, IsClosedEmbedding (c.incl.app n)) ∧
      (∀ n, IsClosedEmbedding (c.F.map (homOfLE (Nat.le_succ n)))) ∧
      ∀ T : Set Y, IsClosed T ↔ ∀ n, IsClosed (c.incl.app n ⁻¹' T)) :=
  ⟨isClosedEmbedding c, ⟨hasHEP c, isClosedHEP_range c⟩, fun _ => uCompactlyGeneratedSpace c,
    fun _ => t2Space c, fun _ hX => isWeakHausdorff c hX,
    ⟨isClosedEmbedding_incl c, isClosedEmbedding_step c, isClosed_iff c⟩⟩

end StableAdams.ArithmeticFractureSquare.CWCat
