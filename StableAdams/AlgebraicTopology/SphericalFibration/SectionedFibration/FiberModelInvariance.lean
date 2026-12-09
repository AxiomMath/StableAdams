module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberwiseEquivalence
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.PointedFiberTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.NDR
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance

open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem realized_kan_serre {E B : SSet.{u}} (p : E ⟶ B)
    (hp : SSet.modelCategoryQuillen.J.rlp p) :
    IsSerreFibration (SSet.toTop.map p).hom := by
  let : HomotopicalAlgebra.Fibration p := (SSet.modelCategoryQuillen.fibration_iff p).2 hp
  exact (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).1 (StableAdams.GammaSpaceHomotopyTheory.Serre.isSerre_toTop_of_fibration p)

theorem realized_fibre_point_hep {E B : SSet.{u}} (p : E ⟶ B)
    (b : SSet.toTop.obj B) (x : StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre p b) :
    IsClosedHEP.{u} ({x} : Set (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre p b)) := by
  let : CWComplex (Set.univ : Set (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre p b)) :=
    Classical.choice (StableAdams.ArithmeticFractureSquare.SlicedFibre.point_fibre_cw p b)
  exact StableAdams.ArithmeticFractureSquare.CWCat.isClosedHEP_singleton_univ x

theorem realized_fibre_map_weak {n : ℕ} {F G : Rig n ⥤ SSet.{u}}
    (φ : F ⟶ G)
    (hF : ∀ S, SSet.modelCategoryQuillen.J.rlp (F.map (retr0 S)))
    (hG : ∀ S, SSet.modelCategoryQuillen.J.rlp (G.map (retr0 S)))
    (hφ : ∀ S, SSetW.IsWeakEquivalence (φ.app S)) :
    Fibrewise.IsEquivalence (Functor.whiskerRight φ SSet.toTop) := by
  intro S b c h
  subst c
  let a := (SSet.toTop.map (φ.app S)).hom
  let d := (SSet.toTop.map (φ.app (zero n))).hom
  have hsq : (pr (G ⋙ SSet.toTop) S).comp a =
      d.comp (pr (F ⋙ SSet.toTop) S) := by
    have ht := congrArg (fun f ↦ (SSet.toTop.map f).hom) (φ.naturality (retr0 S))
    simpa only [SSet.toTop.map_comp, TopCat.hom_comp, pr, Functor.comp_map, a, d] using ht.symm
  have hw := isCubicalWeakEquivalence_fiberMapOver
    (realized_kan_serre _ (hF S)) (realized_kan_serre _ (hG S))
    a d hsq (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_real _ (hφ S))
    (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_real _ (hφ (zero n))) b
  exact hw

theorem realized_fibre_pointed_path {n : ℕ} (F : Rig n ⥤ SSet.{u})
    (hF : ∀ S, SSet.modelCategoryQuillen.J.rlp (F.map (retr0 S)))
    (S : Rig n) {b c : Bse (F ⋙ SSet.toTop)} (hbc : Joined b c) :
    PointedWeaklyEquivalent
      ⟨Fib (F ⋙ SSet.toTop) S b, secF (F ⋙ SSet.toTop) S b⟩
      ⟨Fib (F ⋙ SSet.toTop) S c, secF (F ⋙ SSet.toTop) S c⟩ := by
  have hs : (pr (F ⋙ SSet.toTop) S).comp (sec (F ⋙ SSet.toTop) S) =
      ContinuousMap.id _ := ContinuousMap.ext (pr_sec _ S)
  exact pointed_fibre_of_joined (pr (F ⋙ SSet.toTop) S) (sec (F ⋙ SSet.toTop) S)
    hs (realized_kan_serre _ (hF S)) hbc
    (realized_fibre_point_hep (F.map (retr0 S)) c (secF (F ⋙ SSet.toTop) S c))

theorem fibre_model_invariance {n : ℕ} {F G : Rig n ⥤ SSet.{u}} (φ : F ⟶ G)
    (hF : ∀ S, SSet.modelCategoryQuillen.J.rlp (F.map (retr0 S)))
    (hG : ∀ S, SSet.modelCategoryQuillen.J.rlp (G.map (retr0 S)))
    (hφ : ∀ S, SSetW.IsWeakEquivalence (φ.app S)) (M : Rig n → PSpace.{u}) :
    (∀ S b, PointedWeaklyEquivalent
      ⟨Fib (F ⋙ SSet.toTop) S b, secF (F ⋙ SSet.toTop) S b⟩ (M S)) ↔
    (∀ S c, PointedWeaklyEquivalent
      ⟨Fib (G ⋙ SSet.toTop) S c, secF (G ⋙ SSet.toTop) S c⟩ (M S)) := by
  have hmap := realized_fibre_map_weak φ hF hG hφ
  have hw : ∀ S b, PointedWeaklyEquivalent
      ⟨Fib (F ⋙ SSet.toTop) S b, secF (F ⋙ SSet.toTop) S b⟩
      ⟨Fib (G ⋙ SSet.toTop) S (SSet.toTop.map (φ.app (zero n)) b),
        secF (G ⋙ SSet.toTop) S (SSet.toTop.map (φ.app (zero n)) b)⟩ := by
    intro S b
    exact pointed_of_weak
      (Fibrewise.mapTo (Functor.whiskerRight φ SSet.toTop) S b _ rfl)
      (Fibrewise.mapTo_point _ _ _ _ _) (hmap S b _ rfl)
  constructor
  · intro h S c
    obtain ⟨b, hb⟩ :=
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_real _ (hφ (zero n))).1 c
    exact .trans _ _ _ (.symm _ _ (realized_fibre_pointed_path G hG S hb))
      (.trans _ _ _ (.symm _ _ (hw S b)) (h S b))
  · intro h S b
    exact .trans _ _ _ (hw S b) (h S _)

theorem hasFibreModel_iff {A B : RigSObj.{u}} (f : A ⟶ B) (hf : RigSObj.IsEquiv f)
    (hA : ∀ (n : ℕ) (I : Vec n) (S : RS n), SSet.modelCategoryQuillen.J.rlp (rretr A.X I S))
    (hB : ∀ (n : ℕ) (I : Vec n) (S : RS n), SSet.modelCategoryQuillen.J.rlp (rretr B.X I S))
    (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) (n : ℕ) (I : Vec n) :
    HasFibreModel A.X n I X ↔ HasFibreModel B.X n I X :=
  fibre_model_invariance (Fibrewise.sections f n I) (hA n I) (hB n I) (hf n I)
    (fun S ↦ ⟨Fobj (realizedFactors X (fun i ↦ I.val i.succ)) S,
      ptF (realizedFactors X (fun i ↦ I.val i.succ)) S⟩)

theorem rigid_fibrewise_of_equivalence {A B : RigSObj.{u}} (f : A ⟶ B)
    (hf : RigSObj.IsEquiv f)
    (hA : ∀ (n : ℕ) (I : Vec n) (S : RS n), SSet.modelCategoryQuillen.J.rlp (rretr A.X I S))
    (hB : ∀ (n : ℕ) (I : Vec n) (S : RS n), SSet.modelCategoryQuillen.J.rlp (rretr B.X I S)) :
    Fibrewise.IsRigidEquivalence f :=
  fun n I ↦ realized_fibre_map_weak (Fibrewise.sections f n I) (hA n I) (hB n I) (hf n I)

end StableAdams.SectionedFibrationInvariance
