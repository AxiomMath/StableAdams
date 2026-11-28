module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.Translation
public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.AssociativeMultiplication
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Translations in a strict simplicial monoid

For a reduced Barratt–Eccles algebra `C` (`AssociativeRectification`: strict associative unital multiplication
`mul`, the simplicial map `muHom C : U C × U C → U C`):

* `lT a : x ↦ a · x` and `rT b : x ↦ x · b` for vertices `a b` (the evaluations
  `InvertibleVertexTranslation.evV` of the multiplication), with strict composition laws `lT_comp`, `rT_comp`,
  `lT_one`, `rT_one`;
* `RInv C`: every vertex has a right inverse in `π₀`; it implies two-sided `π₀`-inverses
  (`exists_inv₂`);
* **`lT_weak`**, **`rT_weak`**: under `RInv C`, translation by any vertex is a weak equivalence
  (homotopy inverse: translation by a representative of the inverse class).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification StableAdams.GammaSpaceHomotopyTheory.InvertibleVertexTranslation StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU
  StableAdams.GammaSpaceHomotopyTheory.PtSSet

variable {C : Tmonad.{u}.Algebra}

/-- Left translation `x ↦ a · x`. -/
def lT (a : (U C) _⦋0⦌) : U C ⟶ U C := evV ((β_ (U C) (U C)).hom ≫ muHom C) a

/-- Right translation `x ↦ x · b`. -/
def rT (b : (U C) _⦋0⦌) : U C ⟶ U C := evV (muHom C) b

/-- The degeneracy of a vertex into degree `k`. -/
abbrev dg (k : SimplexCategoryᵒᵖ) (a : (U C) _⦋0⦌) : C.A.obj k :=
  (C.A.map (k.unop.const ⦋0⦌ 0).op).toFun a

lemma lT_app (a : (U C) _⦋0⦌) (k : SimplexCategoryᵒᵖ) (x : (U C).obj k) :
    (lT a).app k x = mul (dg k a) x := rfl

lemma rT_app (b : (U C) _⦋0⦌) (k : SimplexCategoryᵒᵖ) (x : (U C).obj k) :
    (rT b).app k x = mul x (dg k b) := rfl

lemma dg_zero (a : (U C) _⦋0⦌) : dg (op ⦋0⦌) a = a := by
  change (U C).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op a = a
  rw [← SimplexCategory.eq_const_to_zero (𝟙 ⦋0⦌), op_id, CategoryTheory.Functor.map_id_apply]

lemma dg_mul (k : SimplexCategoryᵒᵖ) (a b : (U C) _⦋0⦌) :
    dg k (mul (k := op ⦋0⦌) a b) = mul (dg k a) (dg k b) := mul_map _ a b

lemma dg_one (k : SimplexCategoryᵒᵖ) : dg k (C := C) (C.A.obj (op ⦋0⦌)).point = (C.A.obj k).point :=
  (C.A.map _).map_point

lemma lT_comp (a c : (U C) _⦋0⦌) : lT a ≫ lT c = lT (mul (k := op ⦋0⦌) c a) := by
  ext k x
  change mul (dg k c) (mul (dg k a) x) = mul (dg k (mul (k := op ⦋0⦌) c a)) x
  rw [dg_mul]
  exact (mul_assoc' (C := C) (k := k) _ _ _).symm

lemma rT_comp (b c : (U C) _⦋0⦌) : rT b ≫ rT c = rT (mul (k := op ⦋0⦌) b c) := by
  ext k x
  change mul (mul x (dg k b)) (dg k c) = mul x (dg k (mul (k := op ⦋0⦌) b c))
  rw [dg_mul]
  exact mul_assoc' (C := C) (k := k) _ _ _

lemma lT_one : lT (C := C) (C.A.obj (op ⦋0⦌)).point = 𝟙 (U C) := by
  ext k x
  change mul (dg k (C.A.obj (op ⦋0⦌)).point) x = x
  rw [dg_one]
  exact one_mul' (C := C) (k := k) x

lemma rT_one : rT (C := C) (C.A.obj (op ⦋0⦌)).point = 𝟙 (U C) := by
  ext k x
  change mul x (dg k (C.A.obj (op ⦋0⦌)).point) = x
  rw [dg_one]
  exact mul_one' (C := C) (k := k) x

lemma lT_app0 (a x : (U C) _⦋0⦌) : (lT a).app _ x = mul (k := op ⦋0⦌) a x := by
  rw [lT_app, dg_zero]

lemma rT_app0 (b x : (U C) _⦋0⦌) : (rT b).app _ x = mul (k := op ⦋0⦌) x b := by
  rw [rT_app, dg_zero]

/-! ### `π₀`-inverses -/

variable (C) in
/-- **Every vertex has a right inverse in `π₀`.** -/
def RInv : Prop :=
  ∀ a : (U C) _⦋0⦌, ∃ w : (U C) _⦋0⦌,
    SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a w) = SSet.π₀.mk (C.A.obj (op ⦋0⦌)).point

lemma mk_mul_right {a x x' : (U C) _⦋0⦌} (h : SSet.π₀.mk (X := U C) x = SSet.π₀.mk x') :
    SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a x) = SSet.π₀.mk (mul (k := op ⦋0⦌) a x') := by
  rw [← lT_app0, ← lT_app0, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]

lemma mk_mul_left {a a' x : (U C) _⦋0⦌} (h : SSet.π₀.mk (X := U C) a = SSet.π₀.mk a') :
    SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a x) = SSet.π₀.mk (mul (k := op ⦋0⦌) a' x) := by
  rw [← rT_app0, ← rT_app0, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, h]

/-- **Right `π₀`-inverses are two-sided.** -/
theorem exists_inv₂ (hC : RInv C) (a : (U C) _⦋0⦌) : ∃ w : (U C) _⦋0⦌,
    SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a w) = SSet.π₀.mk (C.A.obj (op ⦋0⦌)).point ∧
    SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) w a) = SSet.π₀.mk (C.A.obj (op ⦋0⦌)).point := by
  obtain ⟨w, hw⟩ := hC a
  obtain ⟨v, hv⟩ := hC w
  have hav : SSet.π₀.mk (X := U C) a = SSet.π₀.mk v := by
    calc SSet.π₀.mk (X := U C) a
        = SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a (C.A.obj (op ⦋0⦌)).point) :=
          congrArg (SSet.π₀.mk (X := U C)) (mul_one' (C := C) (k := op ⦋0⦌) a).symm
      _ = SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) a (mul (k := op ⦋0⦌) w v)) :=
          mk_mul_right hv.symm
      _ = SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) (mul (k := op ⦋0⦌) a w) v) :=
          congrArg (SSet.π₀.mk (X := U C)) (mul_assoc' (C := C) (k := op ⦋0⦌) a w v).symm
      _ = SSet.π₀.mk (X := U C) (mul (k := op ⦋0⦌) (C.A.obj (op ⦋0⦌)).point v) := mk_mul_left hw
      _ = SSet.π₀.mk (X := U C) v :=
          congrArg (SSet.π₀.mk (X := U C)) (one_mul' (C := C) (k := op ⦋0⦌) v)
  exact ⟨w, hw, (mk_mul_right hav).trans hv⟩

/-! ### Translations are weak -/

/-- **Left translation by a vertex is a weak equivalence** (every vertex `π₀`-invertible). -/
theorem lT_weak (hC : RInv C) (a : (U C) _⦋0⦌) : SSetW.IsWeakEquivalence (lT a) := by
  obtain ⟨w, h1, h2⟩ := exists_inv₂ hC a
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map (lT w)).hom) ?_ ?_
  · rw [← realize_comp, lT_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (evV_homotopic_of_mk _ h2).symm ?_
    show IsWeakHomotopyEquivalence (SSet.toTop.map (lT (C := C) (C.A.obj (op ⦋0⦌)).point)).hom
    rw [lT_one, realize_id]
    exact IsWeakHomotopyEquivalence.id
  · rw [← realize_comp, lT_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (evV_homotopic_of_mk _ h1).symm ?_
    show IsWeakHomotopyEquivalence (SSet.toTop.map (lT (C := C) (C.A.obj (op ⦋0⦌)).point)).hom
    rw [lT_one, realize_id]
    exact IsWeakHomotopyEquivalence.id

/-- **Right translation by a vertex is a weak equivalence** (every vertex `π₀`-invertible). -/
theorem rT_weak (hC : RInv C) (b : (U C) _⦋0⦌) : SSetW.IsWeakEquivalence (rT b) := by
  obtain ⟨w, h1, h2⟩ := exists_inv₂ hC b
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := (SSet.toTop.map (rT w)).hom) ?_ ?_
  · rw [← realize_comp, rT_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (evV_homotopic_of_mk _ h1).symm ?_
    show IsWeakHomotopyEquivalence (SSet.toTop.map (rT (C := C) (C.A.obj (op ⦋0⦌)).point)).hom
    rw [rT_one, realize_id]
    exact IsWeakHomotopyEquivalence.id
  · rw [← realize_comp, rT_comp]
    refine IsWeakHomotopyEquivalence.of_homotopic (evV_homotopic_of_mk _ h2).symm ?_
    show IsWeakHomotopyEquivalence (SSet.toTop.map (rT (C := C) (C.A.obj (op ⦋0⦌)).point)).hom
    rw [rT_one, realize_id]
    exact IsWeakHomotopyEquivalence.id

end StableAdams.GammaSpaceHomotopyTheory.GrouplikeOmegaSpectrum
