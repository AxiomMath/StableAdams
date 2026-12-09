/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.FiniteSingularCohomology
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.AmbientNeighborhood
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ConstantDirectImage
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.FiniteCoverDegreeOne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree-one base-local killing of constant finite-pushforward classes, in sheaf form

* **`constPushKill_one`**: every `x ∈ Ext¹(ℤ, β_* 𝔽_p)` on `AffPt R`, for `A` finite over `R`, dies étale-locally
  around every prime of `R`: there are an étale `R → R'` and a prime of `R'` over the given prime with
  `pullTop (AffPt R' ⟶ AffPt R) x = 0`. No killability hypothesis: `exists_base_etale_kill_h1` replaces
  `exists_base_etale_kill_of_killable` in the proof of `constPushKill_of_killable`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian AlgebraicGeometry TensorProduct StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.SheafCech StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.HigherKilling

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {p : ℕ} [Fact p.Prime] {R A : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
  [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [Algebra R A] [IsScalarTower ℂ R A] [Module.Finite R A]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- **Degree-one base-local killing of constant finite-pushforward classes, in sheaf form**, unconditionally
(`exists_base_etale_kill_h1`). -/
theorem constPushKill_one
    (x : Ext.{0} (topFree (TopCat.of (AffPt R)))
      ((oPush (ptHom (IsScalarTower.toAlgHom ℂ R A))).obj (kX (ZMod p) A)) (0 + 1))
    (𝔭 : Ideal R) [𝔭.IsPrime] :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R') (Q : Ideal R') (_ : Q.IsPrime),
      Q.comap (algebraMap R R') = 𝔭 ∧
        (letI : Algebra ℂ R' := ((algebraMap R R').comp (algebraMap ℂ R)).toAlgebra
        haveI : IsScalarTower ℂ R R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
        pullTop (ptHom (IsScalarTower.toAlgHom ℂ R R')) x = 0) := by
  let c := constPushClass x
  let c' := ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (algOverIso (R := R) A).hom)) (0 + 1) c
  obtain ⟨R', _, _, _, Q, hQp, hQ, hk⟩ := exists_base_etale_kill_h1 (A := R) A c' 𝔭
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
  let c₀ := affPtConstExtEquivSucc (ZMod p) ⊤ 0
    (anExtEquiv _ (isFiniteClosed_ptHom_tower (R := R) (A := A)) (kX (ZMod p) A) (0 + 1) x)
  have hid : c₀ = ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).hom) (0 + 1) c := by
    change c₀ = ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).hom) (0 + 1)
      (ConstCoh.Hmap (ZMod p) (TopCat.toSSet.map (fullTop A).inv) (0 + 1) c₀)
    rw [← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      ConstCoh.Hmap_id]
    rfl
  have hfac : specHom (tensorRight (R := R) (A := A) (B := R')) = (algOverIso (R := R) (R' ⊗[R] A)).inv ≫
      bcHom (A := R) R' A ≫ (algOverIso (R := R) A).hom := by
    ext1
    rfl
  change ConstCoh.Hmap (ZMod p) _ (0 + 1) c₀ = 0
  rw [hid, ← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, restrMap_fullTop, Functor.map_comp,
    ConstCoh.Hmap_comp_apply, hfac, Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply,
    Functor.map_comp, Functor.map_comp, ConstCoh.Hmap_comp_apply]
  change ConstCoh.Hmap (ZMod p) _ (0 + 1) (ConstCoh.Hmap (ZMod p) _ (0 + 1)
    (ConstCoh.Hmap (ZMod p) _ (0 + 1) c')) = 0
  rw [hk, map_zero, map_zero]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
