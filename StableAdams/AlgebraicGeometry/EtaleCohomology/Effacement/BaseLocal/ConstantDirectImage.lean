/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.TensorBaseChange
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.BaseClass
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.GenusZeroFibration
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.FiniteCover
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.AmbientNeighborhood
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-local killing of constant finite-pushforward classes, in sheaf form

Let `R` be a finite-type `ℂ`-algebra, `A` a finite `R`-algebra of finite type over `ℂ`, and
`x ∈ Ext^{n+1}(ℤ, β_* 𝔽_p)` a global class on `AffPt R`, where `β : AffPt A ⟶ AffPt R` and `𝔽_p` is the constant
sheaf on `AffPt A`.

* `fullTop`: the identification of the whole open of `AffPt A` with `Pt(Spec A)`.
* `constPushClass`: the singular class on `Pt(Spec A)` of `x` (`anExtEquiv`, `affPtConstExtEquivSucc`).
* `restrMap_fullTop`: the base-changed square of point spaces is the scheme square, by `specHom_pt`.
* **`constPushKill_of_killable`**: if `constPushClass x` is `Killable`, then for every prime `𝔭` of `R` there are an
  étale `R → R'` and a prime of `R'` over `𝔭` such that `x` dies along `AffPt R' ⟶ AffPt R`, as a sheaf class
  (`pullTop`).

This combines `exists_base_etale_kill_of_killable` with `pullTop_const_eq_zero_of_tensor`. It is the
sheaf form, without the `zSheaf0` base-change map, of base-local killing, in the form used by the
stages of the frame dévissage.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- The whole open of `AffPt A` as the analytic space of `Spec A`. -/
abbrev fullTop (A : Type) [CommRing A] [Algebra ℂ A] :
    TopCat.of (⊤ : Opens (TopCat.of (AffPt A))) ≅ ptFunctor.obj (Over.mk (specStr A)) :=
  fullOpenIso (⊤ : Opens (TopCat.of (AffPt A))) (fun _ => trivial)

variable {p : ℕ} [Fact p.Prime] {R A : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra R A] [IsScalarTower ℂ R A] [Module.Finite R A]

/-- **The singular class on `Pt(Spec A)` of a constant finite-pushforward class.** -/
def constPushClass {n : ℕ}
    (x : Ext.{0} (topFree (TopCat.of (AffPt R)))
      ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj (kX (ZMod p) A)) (n + 1)) :
    ConstCoh.H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj (Over.mk (specStr A)))) (n + 1) :=
  ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).inv) (n + 1)
    (affPtConstExtEquivSucc (ZMod p) ⊤ n
      (anExtEquiv _ (isFiniteClosed_ptHom_tower (R := R) (A := A)) (kX (ZMod p) A) (n + 1) x))

omit [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ A] [Module.Finite R A] in
/-- **The base-changed square of point spaces is the scheme square.** -/
lemma restrMap_fullTop {A' : Type} [CommRing A'] [Algebra ℂ A'] (α : A →ₐ[ℂ] A') :
    restrMap (ptHom α) ⊤ ≫ (fullTop A).hom =
      (fullOpenIso ((Opens.map (ptHom α)).obj ⊤) (fun _ => trivial)).hom ≫ ptFunctor.map (specHom α) := by
  ext x
  exact (specHom_pt α x.1).symm

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **Base-local killing of killable constant finite-pushforward classes, in sheaf form.** -/
theorem constPushKill_of_killable {n : ℕ}
    (x : Ext.{0} (topFree (TopCat.of (AffPt R)))
      ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj (kX (ZMod p) A)) (n + 1))
    (hkill : Killable p (Over.mk (specStr A)) (n + 1) (constPushClass x)) (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔭 ∧
        (letI : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
        haveI : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R R')) x = 0) := by
  let c := constPushClass x
  let c' := ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (algOverIso (R := R) A).hom)) (n + 1) c
  obtain ⟨R', _, _, _, Q, hQp, hQ, hk⟩ := exists_base_etale_kill_of_killable (A := R) A c'
    (killable_of_iso (algOverIso (R := R) A) c' (by
      rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
      exact hkill)) 𝔭
  refine ⟨R', inferInstance, inferInstance, inferInstance, Q, hQp, hQ, ?_⟩
  let _ : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
  have : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ R (R' ⊗[R] A) := IsScalarTower.of_algebraMap_eq fun r => by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
    rfl
  have : Algebra.FiniteType R R' := inferInstance
  have hR' : Algebra.FiniteType ℂ R' := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have : Algebra.FiniteType R' (R' ⊗[R] A) := inferInstance
  have : Algebra.FiniteType R (R' ⊗[R] A) := Algebra.FiniteType.trans (S := R') inferInstance inferInstance
  have hA' : Algebra.FiniteType ℂ (R' ⊗[R] A) := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  apply pullTop_const_eq_zero_of_tensor (R := R) (A := A) (B := R') (ZMod p) x
  let c₀ := affPtConstExtEquivSucc (ZMod p) ⊤ n
    (anExtEquiv _ (isFiniteClosed_ptHom_tower (R := R) (A := A)) (kX (ZMod p) A) (n + 1) x)
  have hid : c₀ = ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).hom) (n + 1) c := by
    change c₀ = ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).hom) (n + 1)
      (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).inv) (n + 1) c₀)
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      ConstCoh.Hmap_id]
    rfl
  have hfac : specHom (tensorRight (R := R) (A := A) (B := R')) = (algOverIso (R := R) (R' ⊗[R] A)).inv ≫
      bcHom (A := R) R' A ≫ (algOverIso (R := R) A).hom := by
    ext1
    rfl
  change ConstCoh.Hmap (ZMod p) _ (n + 1) c₀ = 0
  rw [hid, ← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, restrMap_fullTop, Functor.map_comp,
    ConstCoh.Hmap_comp_apply, hfac, Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply,
    Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply]
  change ConstCoh.Hmap (ZMod p) _ (n + 1) (ConstCoh.Hmap (ZMod p) _ (n + 1)
    (ConstCoh.Hmap (ZMod p) _ (n + 1) c')) = 0
  rw [hk, map_zero, map_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
