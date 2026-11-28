module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.CrossProduct
import StableAdams.AlgebraicTopology.Cohomology.Cup.KroneckerCrossVanishing

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

abbrev HQ (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℚ :=
  ((TopCat.toSSet.obj X).chainComplex QObj).homology n

abbrev pairing {X : TopCat.{0}} {n : ℕ} (a : H X n) (z : HQ X n) : ℚ :=
  X.singularKronecker ℚ n a z

theorem pairing_add_left {X : TopCat.{0}} {n : ℕ} (a b : H X n) (z : HQ X n) :
    pairing (a + b) z = pairing a z + pairing b z := by
  simp only [pairing, map_add]
  rfl

theorem pairing_zsmul_left {X : TopCat.{0}} {n : ℕ} (m : ℤ) (a : H X n) (z : HQ X n) :
    pairing (m • a) z = m * pairing a z := by
  simp only [pairing, map_zsmul]
  change m • pairing a z = _
  simp [zsmul_eq_mul]

def crossClass {X Y : TopCat.{0}} {p q : ℕ} (z : HQ X p) (w : HQ Y q) :
    HQ (X ⊗ Y) (p + q) :=
  homologyCross X Y p q (TensorProduct.tmul ℚ z w)

theorem pairing_crossClass {X Y : TopCat.{0}} {p q : ℕ}
    (a : H X p) (b : H Y q) (z : HQ X p) (w : HQ Y q) :
    pairing (cross a b) (crossClass z w) = pairing a z * pairing b w := by
  have h := ConcreteCategory.congr_hom (homologyCross_kronecker a b)
    (TensorProduct.tmul ℚ z w)
  change pairing (cross a b) (crossClass z w) =
    (λ_ QObj).hom (TensorProduct.tmul ℚ (pairing a z) (pairing b w)) at h
  simpa only [ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul] using h

theorem pairing_fst_crossClass_zero {X Y : TopCat.{0}} {p q : ℕ} (hq : 0 < q)
    (a : H X (p + q)) (z : HQ X p) (w : HQ Y q) :
    pairing (pullback (CartesianMonoidalCategory.fst X Y) (p + q) a)
      (crossClass z w) = 0 := by
  have h := ConcreteCategory.congr_hom (homologyCross_kronecker_fst_zero hq a)
    (TensorProduct.tmul ℚ z w)
  exact h

theorem exists_cross {X Y : TopCat.{0}} {p q : ℕ} (hq : 0 < q)
    (z : HQ X p) (w : HQ Y q) :
    ∃ v : HQ (X ⊗ Y) (p + q),
      (∀ (a : H X p) (b : H Y q),
        pairing (cup (pullback (CartesianMonoidalCategory.fst X Y) p a)
          (pullback (CartesianMonoidalCategory.snd X Y) q b)) v =
            pairing a z * pairing b w) ∧
      (∀ a : H X (p + q),
        pairing (pullback (CartesianMonoidalCategory.fst X Y) (p + q) a) v = 0) := by
  refine ⟨crossClass z w, ?_, ?_⟩
  · intro a b
    rw [← cross_eq_cup]
    exact pairing_crossClass a b z w
  · intro a
    exact pairing_fst_crossClass_zero hq a z w

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
