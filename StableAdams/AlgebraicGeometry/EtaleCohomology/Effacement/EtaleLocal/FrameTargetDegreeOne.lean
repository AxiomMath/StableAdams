/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.DegreeOne
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ModelBoundary
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import StableAdams.Topology.Sheaves.DirectImage.BaseChangeConstantSheaf
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ConstantDirectImage
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DevissageStages
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.DegreeZeroLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `EtH0Lift` for pushed closed restrictions, and degree one for the frame target

* **`etH0Lift_pushRestrC`**: for `S` finite over `ℂ[x₁, …, x_m]`, `J ⊆ S` and a finite discrete group `G`, the pushed
  restriction `π_* G ⟶ π_*(i_* G)` (`π = coordHom`, `i : AffPt(S ⧸ J) ⟶ AffPt S`) satisfies `EtH0Lift`. On
  an étale tower `ℂ[x] → R' → R''` its pullback is identified, by three isomorphisms of arrows (`liftAt_of_iso`),
  with the lifting problem of `exists_etale_lift_restrC` over `R''` for `A = R'' ⊗ S` and `I = J·A`: the tower iso (`pullCompIso`,
  `etPt_tower`), the étale base change (`etSq`, `isIso_bc_etSq`) and the closed base change (`closedSq`, `bc_restrC`).
* **`frame_etKill_target_one`**: for the frame model, the target `π̄_*(j'_! G)` of the frame
  embedding satisfies `EtKill` in degree one (`etKill_one_of_lift`, with `etKill_push_rank` for
  `π̄_* G`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian TensorProduct StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstructibleEffacement

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section


variable {m : ℕ} (S : Type) [CommRing S] [Algebra ℂ S] [Algebra (MvPolynomial (Fin m) ℂ) S]
  [IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) S] [Module.Finite (MvPolynomial (Fin m) ℂ) S] [Algebra.FiniteType ℂ S]
  (J : Ideal S) (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] [TopologicalSpace G]
  [DiscreteTopology G] [IsTopologicalAddGroup G]

omit [Algebra.FiniteType ℂ S] in
set_option maxHeartbeats 4000000 in
/-- **`EtH0Lift` for the pushed restriction of a constant sheaf to a closed part** of a finite `ℂ[x]`-algebra. -/
theorem etH0Lift_pushRestrC :
    EtH0Lift ((oPush (coordHom (IsScalarTower.toAlgHom ℂ (MvPolynomial (Fin m) ℂ) S))).map
      (restrC (ptHom (Ideal.Quotient.mkₐ ℂ J)) (AddCommGrpCat.of G))) := by
  apply etH0Lift_of_liftAt
  intro R' _ _ _
  let _ : Algebra ℂ R' :=
    ((algebraMap (MvPolynomial (Fin m) ℂ) R').comp (algebraMap ℂ (MvPolynomial (Fin m) ℂ))).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro R'' _ _ _
  let _ : Algebra ℂ R'' := ((algebraMap R' R'').comp (algebraMap ℂ R')).toAlgebra
  have : IsScalarTower ℂ R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := towerAlg (m := m) (R' := R') (R'' := R'')
  have : IsScalarTower (MvPolynomial (Fin m) ℂ) R' R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.Etale (MvPolynomial (Fin m) ℂ) R'' := Algebra.Etale.comp (MvPolynomial (Fin m) ℂ) R' R''
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) R'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FiniteType (MvPolynomial (Fin m) ℂ) R'' := inferInstance
  have : Algebra.FiniteType ℂ R'' :=
    Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance
  have hpt := etPt_tower (m := m) (R' := R') (R'' := R'')
  let P := MvPolynomial (Fin m) ℂ
  let π := coordHom (IsScalarTower.toAlgHom ℂ P S)
  let i := ptHom (Ideal.Quotient.mkₐ ℂ J)
  let r := restrC i (AddCommGrpCat.of G)
  let T := R'' ⊗[P] S
  let _ : Algebra S T := (tensorRight (R := P) (A := S) (B := R'')).toRingHom.toAlgebra
  have : IsScalarTower ℂ S T := IsScalarTower.of_algebraMap_eq fun c =>
    ((tensorRight (R := P) (A := S) (B := R'')).commutes c).symm
  let t := ptHom (tensorRight (R := P) (A := S) (B := R''))
  let β := ptHom (IsScalarTower.toAlgHom ℂ R'' T)
  -- GL
  have h3 : LiftAt R'' ((oPush β).map
      (restrC (ptHom (Ideal.Quotient.mkₐ ℂ (J.map (algebraMap S T)))) (AddCommGrpCat.of G))) :=
    liftAt_restrC R'' T (J.map (algebraMap S T)) G
  -- step 3: the closed square
  let w2 := closedSq (R := S) (B := T) J
  let CSJ := (constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt (S ⧸ J)))) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of G)
  have hiso : IsIso ((bc w2).app CSJ) := isIso_bc_closedSq (B := T) J CSJ
  let E : (oPull t).obj ((oPush i).obj CSJ) ≅ (oPush (ptHom (Ideal.Quotient.mkₐ ℂ (J.map (algebraMap S T))))).obj
      ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt (T ⧸ J.map (algebraMap S T))))) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of G)) :=
    @asIso _ _ _ _ ((bc w2).app CSJ) hiso ≪≫ (oPush _).mapIso (constPullIso (ptHom (quotMapB (B := T) J)) (AddCommGrpCat.of G))
  have hr := bc_restrC w2 (AddCommGrpCat.of G)
  have hsq3 : restrC (ptHom (Ideal.Quotient.mkₐ ℂ (J.map (algebraMap S T)))) (AddCommGrpCat.of G) ≫ E.inv =
      (constPullIso t (AddCommGrpCat.of G)).inv ≫ (oPull t).map r := by
    rw [Iso.comp_inv_eq]
    refine hr.symm.trans ?_
    simp only [E, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rfl
  have h2 : LiftAt R'' ((oPush β).map ((oPull t).map r)) := by
    refine liftAt_of_iso ((oPush β).mapIso (constPullIso t (AddCommGrpCat.of G)).symm)
      ((oPush β).mapIso E.symm) ?_ h3
    simp only [Functor.mapIso_hom, Iso.symm_hom]
    rw [← Functor.map_comp, ← Functor.map_comp, hsq3]
  -- step 2: the étale base-change square
  let w1 := etSq (m := m) (A := S) (R' := R'')
  let CS := (constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt S))) AddCommGrpCat.{0}).obj
    (AddCommGrpCat.of G)
  have hb2 : IsIso ((bc w1).app CS) := isIso_bc_etSq (m := m) (A := S) (R' := R'') CS
  have hb3 : IsIso ((bc w1).app ((oPush i).obj CSJ)) := isIso_bc_etSq (m := m) (A := S) (R' := R'') _
  have h1 : LiftAt R'' ((oPull (etPt (m := m) (R' := R''))).map ((oPush π).map r)) := by
    refine liftAt_of_iso (@asIso _ _ _ _ ((bc w1).app CS) hb2).symm
      (@asIso _ _ _ _ ((bc w1).app ((oPush i).obj CSJ)) hb3).symm ?_ h2
    have hn := (bc w1).naturality r
    simp only [Functor.comp_map] at hn
    simp only [Iso.symm_hom, asIso_inv]
    exact (IsIso.eq_inv_comp _).2 ((Category.assoc _ _ _).symm.trans ((IsIso.comp_inv_eq _).2 hn.symm))
  -- step 1: the tower
  let N : oPull (etPt (m := m) (R' := R')) ⋙ oPull (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) ≅
      oPull (etPt (m := m) (R' := R'')) :=
    (pullCompIso (ptHom (IsScalarTower.toAlgHom ℂ R' R'')) (etPt (m := m) (R' := R'))).symm ≪≫
      eqToIso (congrArg oPull hpt.symm)
  refine liftAt_of_iso (N.app _).symm (N.app _).symm ?_ h1
  have hn := N.inv.naturality ((oPush π).map r)
  simp only [Functor.comp_map] at hn
  exact hn

end

section frame

open AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.Artin

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)

include hfin in
/-- **Degree one for the target of the frame embedding.** -/
theorem frame_etKill_target_one {p : ℕ} [Fact p.Prime] (hIH : IHk p (m + 1)) (r : ℕ) :
    EtKill (pushRestrSeq (bdIncl δ g hS) (AddCommGrpCat.of (Fin r → ZMod p)) (modelMap δ g hS)).X₁ 1 := by
  have := finiteType_model δ g hS hfin
  let _ : Algebra (MvPolynomial (Fin m) ℂ) S := (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) S :=
    IsScalarTower.of_algebraMap_eq fun r => ((modelPoly δ g hS).commutes r).symm
  have : Module.Finite (MvPolynomial (Fin m) ℂ) S := hfin
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let _ : TopologicalSpace (Fin r → ZMod p) := ⊥
  have : DiscreteTopology (Fin r → ZMod p) := ⟨rfl⟩
  have h2 : EtKill (pushRestrSeq (bdIncl δ g hS) (AddCommGrpCat.of (Fin r → ZMod p)) (modelMap δ g hS)).X₂ (0 + 1) :=
    etKill_push_rank hIH S 0 r _ (AddEquiv.refl _)
  exact etKill_one_of_lift (pushRestrSeq_shortExact (bdIncl δ g hS) _ (modelMap δ g hS)
    (isFiniteClosed_modelMap δ g hS hfin) (isFiniteClosed_bdIncl δ g hS) (injective_bdIncl δ g hS)) h2
    (etH0Lift_pushRestrC S (bdIdeal δ g hS) (Fin r → ZMod p))

end frame

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
