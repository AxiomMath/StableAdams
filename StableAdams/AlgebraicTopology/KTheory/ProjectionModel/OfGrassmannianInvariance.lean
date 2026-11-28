module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.OfGrassmannian
public import StableAdams.Topology.VectorBundle.Classification.HomotopyInvariance
public import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyClass
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.OfHomotopy
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Isomorphism.KZeroEq
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.BlockSumReindex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Matrix Topology
open scoped unitInterval
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ProjectionKZeroComparison
open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

namespace StableAdams.ProjectionModelKZero

variable {X : Type} [TopologicalSpace X] {n N M : ℕ}

theorem ofGrass_aGC_rel (f : C(X, Grass n N)) :
    Cycle.Rel (ofGrass f) (ofGrass (aGC f)) := by
  have h : projectionEntries (aGC f) =
      blockSum (projectionEntries f) (0 : Matrix (Fin 1) (Fin 1) C(X, ℂ)) := by
    ext i j x
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [blockSum_apply_castAdd_castAdd]
      change appRow (appCol (f x).1) i.castSucc j.castSucc = _
      simp [projectionEntries]
    · rw [blockSum_apply_castAdd_natAdd]
      have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      change appRow (appCol (f x).1) i.castSucc (Fin.last N) = 0
      simp
    · have hi : i = 0 := Subsingleton.elim _ _
      rw [blockSum_apply_natAdd_castAdd]
      subst hi
      change appRow (appCol (f x).1) (Fin.last N) j.castSucc = 0
      simp
    · have hi : i = 0 := Subsingleton.elim _ _
      have hj : j = 0 := Subsingleton.elim _ _
      rw [blockSum_apply_natAdd_natAdd]
      subst hi; subst hj
      change appRow (appCol (f x).1) (Fin.last N) (Fin.last N) = 0
      simp
  have he : ofGrass (aGC f) =
      (⟨N + 1, blockSum (projectionEntries f) (0 : Matrix (Fin 1) (Fin 1) C(X, ℂ)),
        isStarProjection_blockSum (projectionEntries_isProj f) (IsStarProjection.zero _)⟩ :
        KTheory.Cycle C(X, ℂ)) := Cycle.eq_of_proj_eq h
  rw [he]
  exact Cycle.rel_of_step (Cycle.Step.pad 1)

theorem ofGrass_aItC_rel (f : C(X, Grass n N)) (k : ℕ) :
    Cycle.Rel (ofGrass f) (ofGrass (aItC f k)) := by
  induction k with
  | zero => exact Cycle.rel_refl _
  | succ k ih => exact Cycle.rel_trans ih (ofGrass_aGC_rel _)

theorem ofGrass_cast_rel (h : N = M) (f : C(X, Grass n N)) :
    Cycle.Rel (ofGrass f) (ofGrass (h ▸ f)) := by
  subst h
  exact Cycle.rel_refl _

theorem ginfC_cast (h : N = M) (f : C(X, Grass n N)) :
    ginfC (h ▸ f) = ginfC f := by
  subst h
  rfl

theorem ofGrass_rel_of_ginfC_eq (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (h : ginfC f = ginfC g) : Cycle.Rel (ofGrass f) (ofGrass g) := by
  let f' : C(X, Grass n (M + N)) := Nat.add_comm N M ▸ aItC f M
  have hf : ginfC f' = ginfC f :=
    (ginfC_cast (Nat.add_comm N M) _).trans (ginfC_aItC f M)
  have he : f' = aItC g N := ContinuousMap.ext fun x =>
    (isClosedEmbedding_stgG n (M + N)).injective
      ((ContinuousMap.congr_fun (hf.trans h) x).trans
        (ContinuousMap.congr_fun (ginfC_aItC g N) x).symm)
  exact Cycle.rel_trans (Cycle.rel_trans (ofGrass_aItC_rel f M)
    (ofGrass_cast_rel (Nat.add_comm N M) _))
    (by
      change Cycle.Rel (ofGrass f') (ofGrass g)
      rw [he]
      exact Cycle.rel_symm (ofGrass_aItC_rel g N))

def projectionFamily (f : C(X, Grass n N)) : ProjectionFamily X (Fin N) :=
  ProjectionFamily.ofMatrixSection (projectionEntries f) (projectionEntries_isProj f)

theorem projectionFamily_cycle (f : C(X, Grass n N)) :
    (projectionFamily f).toCycle = ofGrass f := rfl

theorem ofGrass_rel_of_homotopic [CompactSpace X]
    {f g : C(X, Grass n N)} (h : f.Homotopic g) : Cycle.Rel (ofGrass f) (ofGrass g) := by
  obtain ⟨H⟩ := h
  let F : C(X × unitInterval, Grass n N) := H.toContinuousMap.comp
    ⟨Prod.swap, continuous_swap⟩
  let P := projectionFamily F
  have e0 : P.timeSlice 0 = projectionFamily f := by
    ext x i j
    exact congrFun (congrFun (congrArg Subtype.val (H.apply_zero x)) i) j
  have e1 : P.timeSlice 1 = projectionFamily g := by
    ext x i j
    exact congrFun (congrFun (congrArg Subtype.val (H.apply_one x)) i) j
  obtain ⟨e⟩ := P.timeSliceProjectionIso_zero_one
  rw [e0, e1] at e
  exact Cycle.rel_of_rectMvN e.toCycle_rectMvN

theorem ofGrass_rel_of_ginfC_homotopic [CompactSpace X]
    (f : C(X, Grass n N)) (g : C(X, Grass n M))
    (h : (ginfC f).Homotopic (ginfC g)) : Cycle.Rel (ofGrass f) (ofGrass g) := by
  obtain ⟨H⟩ := h
  obtain ⟨L, F, hF⟩ := exists_liftG_of_compact H.toContinuousMap
  let s (t : unitInterval) : C(X, Grass n L) :=
    ⟨fun x => F (t, x), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have e0 : ginfC (s 0) = ginfC f := ContinuousMap.ext fun x =>
    (hF (0, x)).trans (H.apply_zero x)
  have e1 : ginfC (s 1) = ginfC g := ContinuousMap.ext fun x =>
    (hF (1, x)).trans (H.apply_one x)
  have h01 : (s 0).Homotopic (s 1) := ⟨⟨F, fun _ => rfl, fun _ => rfl⟩⟩
  exact Cycle.rel_trans (Cycle.rel_symm (ofGrass_rel_of_ginfC_eq _ _ e0))
    (Cycle.rel_trans (ofGrass_rel_of_homotopic h01) (ofGrass_rel_of_ginfC_eq _ _ e1))

end StableAdams.ProjectionModelKZero
