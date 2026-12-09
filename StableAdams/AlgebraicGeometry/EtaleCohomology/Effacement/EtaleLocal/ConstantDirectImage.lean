/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RingTheory.TotallySplit
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `EtKill` for finite pushforwards of constant sheaves of `𝔽_p`-vector spaces

* `etKill_of_isZero`: zero sheaves satisfy `EtKill`.
* `additive_constantSheaf`: the constant sheaf functor is additive (left adjoint).
* `pushConstBiprodIso`: `f_*` of the constant sheaf of `M ⊞ N` is the biproduct of the two pushforwards.
* `finSuccAddEquiv`: `(Fin (r + 1) → K) ≃+ (Fin r → K) × K`.
* **`etKill_push_rank`**: under `IHk p (m + 1)`, `EtKill` holds in every positive degree for the finite
  pushforward from `A` of the constant sheaf of any group `M ≃+ (Fin r → 𝔽_p)`. The proof is by induction on `r`,
  using `etKill_biprod` and `etKill_push`.

This removes the rank-one restriction on the frame group in the frame dévissage stages.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
 StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ}

/-- **Zero sheaves satisfy `EtKill`.** -/
theorem etKill_of_isZero {F : OSh (TopCat.of (Fin m → ℂ))} (hF : IsZero F) (n : ℕ) : EtKill F n := by
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro z 𝔮 _
  refine ⟨R', inferInstance, Algebra.id R', inferInstance, 𝔮, inferInstance, Ideal.comap_id 𝔮, ?_⟩
  have hz : z = 0 := by
    have : (oPull (etPt (m := m) (R' := R'))).Additive := FiniteAnalytic.additive_oPull _
    have h0 : IsZero ((oPull (etPt (m := m) (R' := R'))).obj F) := Functor.map_isZero _ hF
    rw [← Ext.comp_mk₀_id z, show 𝟙 ((oPull (etPt (m := m) (R' := R'))).obj F) = 0 from h0.eq_of_src _ _,
      Ext.mk₀_zero, Ext.comp_zero]
  rw [hz]
  unfold pullTop
  rw [Ext.mapExactFunctor_zero, Ext.comp_zero]


/-- The constant sheaf functor is additive. -/
instance additive_constantSheaf (X : TopCat.{0}) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).Additive := by
  have := (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{0} isTerminalTop).isLeftAdjoint
  have : (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have : PreservesBinaryBiproducts (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- **`f_*` of a constant sheaf of a biproduct is the biproduct of the pushforwards.** -/
def pushConstBiprodIso {X Y : TopCat.{0}} (f : X ⟶ Y) (M N : AddCommGrpCat.{0}) :
    (oPush f).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj (M ⊞ N)) ≅
      (oPush f).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj M) ⊞
        (oPush f).obj ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).obj N) :=
  have : (oPush f).Additive := additive_pushforward f
  have : PreservesBinaryBiproducts (oPush f) := preservesBinaryBiproducts_of_preservesBiproducts _
  have : PreservesBinaryBiproducts (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  (oPush f).mapIso ((constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}).mapBiprod M N) ≪≫
    (oPush f).mapBiprod _ _

/-- `(Fin (r + 1) → K) ≃+ (Fin r → K) × K`. -/
def finSuccAddEquiv (K : Type) [AddCommGroup K] (r : ℕ) : (Fin (r + 1) → K) ≃+ (Fin r → K) × K :=
  { Fin.succFunEquiv K r with
    map_add' := fun a b => by
      simp only [Equiv.toFun_as_coe, Fin.succFunEquiv_apply, Pi.add_apply, Prod.mk_add_mk]
      rfl }

variable {p : ℕ} [Fact p.Prime]

/-- **`EtKill` for finite pushforwards of constant sheaves of any rank.** -/
theorem etKill_push_rank (hIH : IHk p (m + 1)) (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra (MvPolynomial (Fin m) ℂ) A] [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) A] [Algebra.FiniteType ℂ A]
    [Module.Finite (MvPolynomial (Fin m) ℂ) A] (n : ℕ) :
    ∀ (r : ℕ) (M : AddCommGrpCat.{0}) (_ : M ≃+ (Fin r → ZMod p)),
      EtKill ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) A))).obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).obj M)) (n + 1) := by
  intro r
  induction r with
  | zero =>
    intro M eM
    apply etKill_of_isZero
    have hM : IsZero M := by
      rw [AddCommGrpCat.isZero_iff_subsingleton]
      exact eM.toEquiv.subsingleton
    exact Functor.map_isZero _ (Functor.map_isZero _ hM)
  | succ r ih =>
    intro M eM
    let N₁ := AddCommGrpCat.of (Fin r → ZMod p)
    let N₂ := AddCommGrpCat.of (ZMod p)
    let e : M ≅ N₁ ⊞ N₂ := (eM.trans (finSuccAddEquiv (ZMod p) r)).toAddCommGrpIso ≪≫
      (AddCommGrpCat.biprodIsoProd N₁ N₂).symm
    refine etKill_of_iso ((pushConstBiprodIso _ N₁ N₂).symm ≪≫ (oPush _).mapIso
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A))) AddCommGrpCat.{0}).mapIso e.symm)) ?_
    exact etKill_biprod (ih N₁ (AddEquiv.refl _)) (etKill_push hIH A n)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
