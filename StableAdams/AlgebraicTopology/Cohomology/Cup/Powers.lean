module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.Basic

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti.ChainComplex
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational.Cohomology

theorem pullback_one {X Y : TopCat.{0}} (f : X ⟶ Y) :
    pullback f 0 (one Y) = one X := by
  change homologyMap ((linearYonedaFunctor ℚ (𝟙_ (ModuleCat.{0} ℚ))).map
    (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} ℚ))).op) 0
    ((Y.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ))).homologyπ 0 (Y.constSingularCocycle ℚ (𝟙 _))) = _
  erw [homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  unfold one
  congr 1
  apply moduleCat_iCycles_injective
  erw [iCycles_cyclesMap_linearYonedaFunctor_map_apply,
    TopCat.iCycles_constSingularCocycle, TopCat.iCycles_constSingularCocycle]
  change (SSet.chainComplexMap (TopCat.toSSet.map f) (𝟙_ (ModuleCat.{0} ℚ))).f 0 ≫
    (TopCat.toSSet.obj Y).constCochain (𝟙 _) = (TopCat.toSSet.obj X).constCochain (𝟙 _)
  apply SSet.chainComplex_hom_ext
  intro σ
  simp

def cupPow {X : TopCat.{0}} {k : ℕ} (u : H X k) : (j : ℕ) → H X (k * j)
  | 0 => one X
  | j + 1 => cup (cupPow u j) u

theorem cupPow_zero {X : TopCat.{0}} {k : ℕ} (u : H X k) :
    cupPow u 0 = one X := rfl

theorem cupPow_succ {X : TopCat.{0}} {k : ℕ} (u : H X k) (j : ℕ) :
    cupPow u (j + 1) = cup (cupPow u j) u := rfl

theorem cupPow_one {X : TopCat.{0}} {k : ℕ} (u : H X k) :
    (eqToHom (congrArg (H X) (Nat.mul_one k))) (cupPow u 1) = u :=
  cup_one_left u

theorem pullback_cupPow {X Y : TopCat.{0}} (f : X ⟶ Y) {k : ℕ}
    (u : H Y k) (j : ℕ) :
    pullback f (k * j) (cupPow u j) = cupPow (pullback f k u) j := by
  induction j with
  | zero => exact pullback_one f
  | succ j ih =>
    exact (pullback_cup f (cupPow u j) u).trans
      (congrArg (fun v => cup v (pullback f k u)) ih)

private theorem eqToHom_injective {A B : ModuleCat.{0} ℚ} (h : A = B) :
    Function.Injective (eqToHom h) := by
  subst h
  exact Function.injective_id

theorem cup_cup_swap {X : TopCat.{0}} {p k : ℕ} (hk : Even k)
    (x : H X p) (a b : H X k) :
    cup (cup x b) a = cup (cup x a) b := by
  have h1 := cup_assoc x b a
  have h2 := cup_assoc x a b
  rw [cup_comm_same_even hk b a] at h1
  exact eqToHom_injective _ (h1.trans h2.symm)

theorem cup_cup_self_eq_zero {X : TopCat.{0}} {p k : ℕ}
    (x : H X p) (b : H X k) (hb : cup b b = 0) :
    cup (cup x b) b = 0 := by
  have h := cup_assoc x b b
  rw [hb, cup_zero_right] at h
  exact eqToHom_injective _ (h.trans (map_zero _).symm)

theorem cupPow_add_succ {X : TopCat.{0}} {k : ℕ} (hk : Even k)
    (a b : H X k) (hb : cup b b = 0) (m : ℕ) :
    cupPow (a + b) (m + 1) =
      cupPow a (m + 1) + ((m + 1 : ℕ) : ℤ) • cup (cupPow a m) b := by
  induction m with
  | zero =>
    simp only [cupPow_succ, cupPow_zero, cup_add_right]
    simp
  | succ m ih =>
    rw [cupPow_succ (a + b) (m + 1), ih, cup_add_left,
      cup_zsmul_left, cup_add_right, cup_add_right,
      cup_cup_swap hk (cupPow a m) a b, cup_cup_self_eq_zero _ b hb]
    rw [← cupPow_succ a (m + 1), ← cupPow_succ a m]
    have hc : (((m + 1 + 1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) + 1 := by omega
    rw [add_zero, hc, add_zsmul, one_zsmul]
    exact (add_assoc _ _ _).trans (congrArg _ (add_comm _ _))

end StableAdams.OddSphereHomotopyType.Rational.Cohomology
