module

public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

abbrev H (X : TopCat.{0}) (n : ℕ) : ModuleCat.{0} ℚ :=
  X.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n

def cup {X : TopCat.{0}} {p q : ℕ} (a : H X p) (b : H X q) : H X (p + q) :=
  X.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q (p + q) rfl a b

def one (X : TopCat.{0}) : H X 0 :=
  (X.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
    (𝟙_ (ModuleCat.{0} ℚ))).homologyπ 0 (X.constSingularCocycle ℚ (𝟙 _))

def pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : H Y n ⟶ H X n :=
  TopCat.singularCohomologyMap f n

theorem cup_cast {X : TopCat.{0}} {p q n : ℕ} (h : p + q = n)
    (a : H X p) (b : H X q) :
    (eqToHom (congrArg (H X) h)) (cup a b) =
      X.singularCup ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h a b := by
  subst n
  rfl

theorem cup_assoc {X : TopCat.{0}} {p q r : ℕ}
    (a : H X p) (b : H X q) (c : H X r) :
    (eqToHom (congrArg (H X) (Nat.add_assoc p q r))) (cup (cup a b) c) =
      cup a (cup b c) := by
  rw [cup_cast]
  exact X.singularCup_assoc ℚ (by monoidal) (by monoidal)
    rfl (Nat.add_assoc p q r) rfl rfl a b c

theorem cup_comm_same_even {X : TopCat.{0}} {k : ℕ} (hk : Even k)
    (a b : H X k) : cup a b = cup b a := by
  have hc := TopCat.singularCup_gradedComm_tensorUnit X ℚ
    (μ := (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)
    (by rw [braiding_tensorUnit_left]; monoidal) rfl b a
  have hs : (-1 : ℤ) ^ (k * k) = 1 := (hk.mul_right k).neg_one_pow
  simpa only [hs, one_smul, cup] using hc

theorem cup_one_left {X : TopCat.{0}} {k : ℕ} (a : H X k) :
    (eqToHom (congrArg (H X) (Nat.zero_add k))) (cup (one X) a) = a := by
  rw [cup_cast]
  exact X.singularCup_constSingularCocycle_left ℚ
    (η := 𝟙 _) (by monoidal) (by monoidal) (Nat.zero_add k) a

theorem pullback_cup {X Y : TopCat.{0}} (f : X ⟶ Y) {p q : ℕ}
    (a : H Y p) (b : H Y q) :
    pullback f (p + q) (cup a b) = cup (pullback f p a) (pullback f q b) :=
  (TopCat.singularCup_naturality f ℚ _ _ p q (p + q) rfl a b).symm

theorem cup_add_left {X : TopCat.{0}} {p q : ℕ} (a a' : H X p) (b : H X q) :
    cup (a + a') b = cup a b + cup a' b := by
  exact LinearMap.map_add₂ _ _ _ _

theorem cup_add_right {X : TopCat.{0}} {p q : ℕ} (a : H X p) (b b' : H X q) :
    cup a (b + b') = cup a b + cup a b' := by
  exact map_add _ _ _

theorem cup_zsmul_left {X : TopCat.{0}} {p q : ℕ} (n : ℤ) (a : H X p) (b : H X q) :
    cup (n • a) b = n • cup a b := by
  simp [cup, map_zsmul]

theorem cup_zero_right {X : TopCat.{0}} {p q : ℕ} (a : H X p) :
    cup a (0 : H X q) = 0 := map_zero _

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
