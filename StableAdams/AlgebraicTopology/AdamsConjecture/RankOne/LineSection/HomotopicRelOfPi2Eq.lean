module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import TauCeti.Topology.CWComplex.Classical.Skeleton.Homotopy

@[expose] public section

open Metric Set Topology Topology.RelCWComplex TauCeti
open scoped Topology.Homotopy unitInterval
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.AlgebraicPermutativeCategories

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq

/-- A disk whose boundary is sent to the basepoint tests the specified
homotopy group. Equality on that group gives a homotopy fixed on the boundary. -/
private theorem disk_homotopicRel_of_pi_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {f g : C(X,Y)} (hf : f x₀ = y₀) (hg : g x₀ = y₀) (n : ℕ)
    (hπ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) f hf = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg)
    (a : C(closedBall (0 : Fin n → ℝ) 1, X)) (ha : ∀ t : closedBall (0 : Fin n → ℝ) 1, (t : Fin n → ℝ) ∈ sphere 0 1 → a t = x₀) :
    (f.comp a).HomotopicRel (g.comp a) {t | (t : Fin n → ℝ) ∈ sphere 0 1} := by
  let e := cubeHomeomorphClosedBall (Fin n)
  let u : Ω^ (Fin n) X x₀ := ⟨a.comp (e : C(Fin n → I, closedBall (0 : Fin n → ℝ) 1)), fun t ht =>
    ha (e t) (mem_sphere_zero_iff_norm.2 ((norm_cubeHomeomorphClosedBall_eq_one_iff t).2 ht))⟩
  have h : (StableAdams.CubicalRelativeHomotopy.GenLoop.map f hf u).1.HomotopicRel (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg u).1
      (Cube.boundary (Fin n)) := Quotient.exact (congrFun hπ ⟦u⟧)
  have h' := h.precomp (e.symm : C(closedBall (0 : Fin n → ℝ) 1, Fin n → I))
  have hf' : (StableAdams.CubicalRelativeHomotopy.GenLoop.map f hf u).1.comp (e.symm : C(closedBall (0 : Fin n → ℝ) 1, Fin n → I)) = f.comp a := by
    ext t
    change f (a (e (e.symm t))) = _
    rw [e.apply_symm_apply]
    rfl
  have hg' : (StableAdams.CubicalRelativeHomotopy.GenLoop.map g hg u).1.comp (e.symm : C(closedBall (0 : Fin n → ℝ) 1, Fin n → I)) = g.comp a := by
    ext t
    change g (a (e (e.symm t))) = _
    rw [e.apply_symm_apply]
    rfl
  rw [hf', hg'] at h'
  apply h'.mono
  intro t ht
  apply (norm_cubeHomeomorphClosedBall_eq_one_iff (e.symm t)).1
  change ‖(e (e.symm t) : Fin n → ℝ)‖ = 1
  rw [e.apply_symm_apply]
  exact mem_sphere_zero_iff_norm.mp ht

variable {X : Type*} [TopologicalSpace X] [T2Space X] {C D : Set X} [RelCWComplex C D]

theorem placMarkedRFLine_homotopicRel_of_piTwo_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : Iv J 0 = 1)
    (x₀ : C) (hX : ∀ x : C, (x : X) ∈ (skeletonLT C 2 : Set X) → x = x₀)
    {f g : C(C, line p q J)} {y₀ : line p q J} (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (hπ : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin 2) f hf = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg) :
    f.HomotopicRel g {x : C | (x : X) ∈ (skeletonLT C 2 : Set X)} := by
  have hcell (j : cell C 2) := disk_homotopicRel_of_pi_eq hf hg 2 hπ (cellMap j)
    (fun t ht => hX _ (cellFrontier_subset_skeletonLT 2 j
      ⟨t, ht, (coe_cellMap_apply j t).symm⟩))
  obtain ⟨v,hfv,hvg⟩ := exists_homotopicRel_cellMap 2 f (fun j => g.comp (cellMap j)) hcell
  have hsk : ∀ x : C, (x : X) ∈ (skeletonLT C 3 : Set X) → v x = g x := by
    intro x hx
    obtain hx' | ⟨j,y,hy,hxy⟩ := mem_skeletonLT_or_exists_map (n := 2) hx
    · exact (hfv.fst_eq_snd hx').symm.trans (by rw [hX x hx', hf, hg])
    · let z : closedBall (0 : Fin 2 → ℝ) 1 := ⟨y, mem_closedBall_zero_iff.2 hy.le⟩
      have he : cellMap j z = x := Subtype.ext ((coe_cellMap_apply j z).trans hxy)
      exact he ▸ hvg j z
  exact hfv.trans ((placMarkedRFLine_homotopicRel_of_eq_twoSkeleton p q hpq J hJ hsk).mono
    fun _ hx => skeletonLT_mono (by norm_num) hx)

end StableAdams.PLocalStableAdamsConjecture
