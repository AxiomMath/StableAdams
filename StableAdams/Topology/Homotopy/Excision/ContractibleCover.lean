module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Excision.BlakersMassey
import StableAdams.Topology.Homotopy.MappingPathSpace.LoopShift
import TauCeti.AlgebraicTopology.Homotopy.Relative.Exact
import StableAdams.Tactic.Extensions

@[expose] public section

open Set CategoryTheory TauCeti

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {X : Type*} [TopologicalSpace X] (A B : Set X)

private theorem conePair_connected (c : ↥(A ∩ B)) [ContractibleSpace A] {n : ℕ}
    (h : ∀ (x : ↥(A ∩ B)) i, i < n → Subsingleton (HomotopyGroup (Fin i) ↥(A ∩ B) x)) :
    ∀ i < n, Subsingleton (RelHomotopyGroup (Fin i) (srcPair A B c)) := by
  intro i hi
  apply RelHomotopyGroup.subsingleton_of_subsingleton_homotopyGroup (h c i hi)
  exact (HomotopyGroup.congrEquiv (finSuccEquiv i)).subsingleton_congr.mp
    (StableAdams.ArithmeticFractureSquare.EMPathFibration.subsingleton_homotopyGroup_of_contractible (⟨c.1, c.2.1⟩ : A) (i + 1))

/-- The relative excision map for a two-cone cover is bijective throughout
the Freudenthal range, using absolute connectivity only on the intersection. -/
theorem coneCover_excision_bijective (c : ↥(A ∩ B)) (cover : interior A ∪ interior B = univ)
    [ContractibleSpace A] [ContractibleSpace B] (joined : IsPathConnected (A ∩ B))
    {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ (x : ↥(A ∩ B)) i, i < n → Subsingleton (HomotopyGroup (Fin i) ↥(A ∩ B) x))
    {j : ℕ} (hj : j ≤ 2 * n - 2) :
    Function.Bijective (RelHomotopyGroup.map (N := Fin j) (inclHom A B c)) := by
  apply excision_diagonal_bijective c cover
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)
    (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) joined hn
    (conePair_connected A B c h) _ hj
  apply conePair_connected
  rwa [inter_comm B A]

end StableAdams.PLocalPicardGroup.HomotopyExcision
