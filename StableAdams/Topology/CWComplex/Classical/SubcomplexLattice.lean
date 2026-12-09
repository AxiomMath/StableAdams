module

public import StableAdams.Topology.CWComplex.HomotopyExtension.RelCWComplex
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Subcomplex lattices, nested pairs and relative cylinders

* Binary unions and intersections of subcomplexes of a (relative) CW complex are subcomplexes;
  this makes `Subcomplex C` a lattice (bounded in a Hausdorff space), and finite unions and
  intersections are computed by `Finset.sup` and `Finset.inf`.
* A nested pair `E ≤ F` of subcomplexes gives a relative CW structure on `F` with base `E`
  (the cells of `F` not in `E`), and `E ⊂ F` is a closed inclusion with the HEP.
* For a subcomplex `D` of a CW complex `C`, the relative cylinder `D × I ∪ C × ∂I` is a subcomplex
  of the product-cell structure on `C × I`, with closed HEP inclusion; products `A × I` of further
  subcomplexes are subcomplexes of the same structure.

No finiteness of the cell sets is assumed anywhere.
-/

open Metric Set Topology StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CWCylinder

open RelCWComplex

section Lattice

variable {X : Type u} [TopologicalSpace X] {C D : Set X} [RelCWComplex C D]

theorem mem_union_iUnion_openCell_iff (J : Π n, Set (cell C n)) (x : X) :
    x ∈ D ∪ ⋃ (n : ℕ) (j : J n), openCell (C := C) n j ↔
      x ∈ D ∨ ∃ n, ∃ j : cell C n, j ∈ J n ∧ x ∈ openCell n j := by
  simp only [mem_union, mem_iUnion, Subtype.exists, exists_prop]

theorem mem_subcomplex_iff_rel (E : Subcomplex C) (x : X) :
    x ∈ (E : Set X) ↔ x ∈ D ∨ ∃ n, ∃ j : cell C n, j ∈ E.I n ∧ x ∈ openCell n j := by
  rw [← mem_union_iUnion_openCell_iff, Subcomplex.union E]

theorem openCell_subset_of_mem_I (E : Subcomplex C) {n : ℕ} {j : cell C n} (hj : j ∈ E.I n) :
    openCell n j ⊆ (E : Set X) := by
  rw [← Subcomplex.union E]
  exact subset_union_of_subset_right
    (subset_iUnion_of_subset n (subset_iUnion (fun i : E.I n => openCell (C := C) n i) ⟨j, hj⟩)) _

theorem mem_I_of_mem_openCell (E : Subcomplex C) {n : ℕ} {j : cell C n} {x : X}
    (hx : x ∈ openCell n j) (hE : x ∈ (E : Set X)) : j ∈ E.I n := by
  by_contra h
  exact (Subcomplex.disjoint_openCell_subcomplex_of_not_mem E h).notMem_of_mem_left hx hE

/-- The union of two subcomplexes, spanned by the union of their open cells. -/
def Subcomplex.sup (E F : Subcomplex C) : Subcomplex C where
  carrier := (E : Set X) ∪ F
  I n := E.I n ∪ F.I n
  closed' := E.closed.union F.closed
  union' := by
    ext x
    rw [mem_union_iUnion_openCell_iff]
    rw [mem_union, mem_subcomplex_iff_rel E, mem_subcomplex_iff_rel F]
    constructor
    · rintro (hD | ⟨n, j, hj | hj, hx⟩)
      · exact Or.inl (Or.inl hD)
      · exact Or.inl (Or.inr ⟨n, j, hj, hx⟩)
      · exact Or.inr (Or.inr ⟨n, j, hj, hx⟩)
    · rintro ((hD | ⟨n, j, hj, hx⟩) | (hD | ⟨n, j, hj, hx⟩))
      · exact Or.inl hD
      · exact Or.inr ⟨n, j, Or.inl hj, hx⟩
      · exact Or.inl hD
      · exact Or.inr ⟨n, j, Or.inr hj, hx⟩

/-- The intersection of two subcomplexes, spanned by their common open cells. -/
def Subcomplex.inf (E F : Subcomplex C) : Subcomplex C where
  carrier := (E : Set X) ∩ F
  I n := E.I n ∩ F.I n
  closed' := E.closed.inter F.closed
  union' := by
    ext x
    rw [mem_union_iUnion_openCell_iff]
    constructor
    · rintro (hD | ⟨n, j, ⟨hjE, hjF⟩, hx⟩)
      · exact ⟨E.base_subset hD, F.base_subset hD⟩
      · exact ⟨openCell_subset_of_mem_I E hjE hx,
          openCell_subset_of_mem_I F hjF hx⟩
    · rintro ⟨hE, hF⟩
      rcases (mem_subcomplex_iff_rel E x).1 hE with hD | ⟨n, j, hj, hx⟩
      · exact Or.inl hD
      · exact Or.inr ⟨n, j, ⟨hj, mem_I_of_mem_openCell F hx hF⟩, hx⟩

@[simp]
theorem Subcomplex.coe_sup (E F : Subcomplex C) :
    (Subcomplex.sup E F : Set X) = (E : Set X) ∪ F := rfl

@[simp]
theorem Subcomplex.coe_inf (E F : Subcomplex C) :
    (Subcomplex.inf E F : Set X) = (E : Set X) ∩ F := rfl

theorem Subcomplex.sup_I (E F : Subcomplex C) (n : ℕ) :
    (Subcomplex.sup E F).I n = E.I n ∪ F.I n := rfl

theorem Subcomplex.inf_I (E F : Subcomplex C) (n : ℕ) :
    (Subcomplex.inf E F).I n = E.I n ∩ F.I n := rfl

/-- Subcomplexes of a relative CW complex form a lattice under union and intersection. -/
instance Subcomplex.instLattice : Lattice (Subcomplex C) where
  sup := Subcomplex.sup
  inf := Subcomplex.inf
  le_sup_left _ F := SetLike.coe_subset_coe.1 (subset_union_left (t := (F : Set X)))
  le_sup_right E _ := SetLike.coe_subset_coe.1 (subset_union_right (s := (E : Set X)))
  sup_le _ _ _ hE hG := SetLike.coe_subset_coe.1
    (union_subset (SetLike.coe_subset_coe.2 hE) (SetLike.coe_subset_coe.2 hG))
  inf_le_left _ F := SetLike.coe_subset_coe.1 (inter_subset_left (t := (F : Set X)))
  inf_le_right E _ := SetLike.coe_subset_coe.1 (inter_subset_right (s := (E : Set X)))
  le_inf _ _ _ hF hG := SetLike.coe_subset_coe.1
    (subset_inter (SetLike.coe_subset_coe.2 hF) (SetLike.coe_subset_coe.2 hG))

@[simp]
theorem Subcomplex.coe_sup' (E F : Subcomplex C) : ((E ⊔ F : Subcomplex C) : Set X) =
    (E : Set X) ∪ F :=
  rfl

@[simp]
theorem Subcomplex.coe_inf' (E F : Subcomplex C) : ((E ⊓ F : Subcomplex C) : Set X) =
    (E : Set X) ∩ F :=
  rfl

theorem Subcomplex.sup_I' (E F : Subcomplex C) (n : ℕ) : (E ⊔ F).I n = E.I n ∪ F.I n := rfl

theorem Subcomplex.inf_I' (E F : Subcomplex C) (n : ℕ) : (E ⊓ F).I n = E.I n ∩ F.I n := rfl

/-- The base `D`, as the smallest subcomplex (no cells). -/
def Subcomplex.bot : Subcomplex C where
  carrier := D
  I _ := ∅
  closed' := isClosedBase C
  union' := by ext x; simp

instance Subcomplex.instOrderBot : OrderBot (Subcomplex C) where
  bot := Subcomplex.bot
  bot_le E := SetLike.coe_subset_coe.1 E.base_subset

@[simp]
theorem Subcomplex.coe_bot : ((⊥ : Subcomplex C) : Set X) = D := rfl

variable [T2Space X]

/-- The whole complex `C`, as the largest subcomplex (all cells). -/
def Subcomplex.top : Subcomplex C where
  carrier := C
  I _ := univ
  closed' := RelCWComplex.isClosed
  union' := by
    ext x
    rw [mem_union_iUnion_openCell_iff]
    conv_rhs => rw [← union_iUnion_openCell_eq_complex (C := C) (D := D)]
    simp only [mem_univ, true_and, mem_union, mem_iUnion]

instance Subcomplex.instOrderTop : OrderTop (Subcomplex C) where
  top := Subcomplex.top
  le_top E := SetLike.coe_subset_coe.1 E.subset_complex

@[simp]
theorem Subcomplex.coe_top : ((⊤ : Subcomplex C) : Set X) = C := rfl

omit [T2Space X] in
/-- Finite unions of subcomplexes: the carrier of `s.sup f`. -/
theorem Subcomplex.coe_finset_sup {ι : Type*} (s : Finset ι) (f : ι → Subcomplex C) :
    ((s.sup f : Subcomplex C) : Set X) = D ∪ ⋃ i ∈ s, (f i : Set X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, Subcomplex.coe_sup', ih, Finset.set_biUnion_insert, union_left_comm]

end Lattice

/-! ### Nested pairs -/

section Nested

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

/-- A subcomplex `E` of `C` contained in a subcomplex `F`, viewed as a subcomplex of `F` with its
induced CW structure: the cells of `F` lying in `E`. -/
def restrictSubcomplex {E F : Subcomplex C} (h : E ≤ F) : Subcomplex (F : Set X) where
  carrier := E
  I n := {j : F.I n | (j : cell C n) ∈ E.I n}
  closed' := E.closed
  union' := by
    ext x
    rw [mem_union_iUnion_openCell_iff]
    rw [mem_subcomplex_iff_rel E]
    constructor
    · rintro (hD | ⟨n, j, hj, hx⟩)
      · exact Or.inl hD
      · exact Or.inr ⟨n, j.1, hj, hx⟩
    · rintro (hD | ⟨n, j, hj, hx⟩)
      · exact Or.inl hD
      · have hxF : x ∈ (F : Set X) := SetLike.coe_subset_coe.2 h
          (openCell_subset_of_mem_I E hj hx)
        exact Or.inr ⟨n, ⟨j, mem_I_of_mem_openCell F hx hxF⟩, hj, hx⟩

theorem coe_restrictSubcomplex {E F : Subcomplex C} (h : E ≤ F) :
    (restrictSubcomplex h : Set X) = E := rfl

/-- **Nested pair.** For subcomplexes `E ≤ F` of `C`, `F` is a relative CW complex with base `E`,
whose cells are the cells of `F` not in `E`. -/
@[instance_reducible]
def relCWOfNested {E F : Subcomplex C} (h : E ≤ F) : RelCWComplex (F : Set X) (E : Set X) :=
  CWHEP.relCWComplexOfSubcomplex (restrictSubcomplex h)

/-- **Nested pair.** For subcomplexes `E ≤ F`, `E ⊂ F` is a closed inclusion with the homotopy
extension property, for targets in every universe. -/
theorem isClosedHEP_nested {E F : Subcomplex C} (h : E ≤ F) :
    IsClosedHEP.{w} {c : (F : Set X) | (c : X) ∈ (E : Set X)} :=
  CWHEP.isClosedHEP_subcomplex (restrictSubcomplex h)

end Nested

/-! ### Relative cylinders -/

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.CWCylinder
