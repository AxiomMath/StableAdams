module

public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.PrismMap
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Topology.Homotopy.HomotopyGroup.LevelHomotopy
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Auxiliary lemmas for the level-zero adjoint

* `psiFun_zero_eq`: on a vertex `φ` of `Ωₛ ∇(HM)(N)` the prism map is the single value `pVal φ 0`;
* `genHom n j : ⦋n⦌ ⟶ ⦋1⦌`, the map with `j` zeros, and `circle_genHom`: the circle operator of
  `genHom n j` sends the generator of the circle to `j`;
* `subsingleton_hg_of_vertices`: a Kan complex whose simplicial `π_{k+1}` is trivial at every vertex
  has trivial `π_{k+1}` at every point of its realization; `subsingleton_hg_module`: this holds
  for a simplicial module whose Moore complex has vanishing `H_{k+1}`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel PtSSet

theorem psiFun_zero_eq {M : Type} [AddCommGroup M] {N : ℕ} (φ : MapFam ptCircle (LK M N) ⦋0⦌) :
    psiFun φ = pVal φ 0 := by
  simp [psiFun]

/-- The circle generator `⦋n⦌ → ⦋1⦌` with `j` zeros. -/
def genHom (n : ℕ) (j : ℕ) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun t => if (t : ℕ) < j then 0 else 1, by
    intro s t hst
    have hst' : (s : ℕ) ≤ t := hst
    show (if (s : ℕ) < j then (0 : Fin 2) else 1) ≤ (if (t : ℕ) < j then 0 else 1)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Fin.zero_le _
    · exfalso
      omega
    · exact le_rfl⟩

theorem circle_genHom (n : ℕ) (j : (circle.obj (op ⦋n⦌)).Elt) :
    (circle.map (genHom n j).op).toFun (cpt 0 0).down = j := by
  change Circle.act (genHom n j).toOrderHom ((0 : Fin 1).succ) = j
  have hc : Circle.cnt (genHom n j).toOrderHom ((0 : Fin 1).succ) = j := by
    unfold Circle.cnt
    let j' : Fin (n + 1) := ⟨j, j.isLt⟩
    rw [show (Finset.univ.filter fun t : Fin (n + 1) => (genHom n j).toOrderHom t < (0 : Fin 1).succ) =
        Finset.Iio j' by
      ext t
      rw [Finset.mem_Iio, Finset.mem_filter]
      rw [iff_true_intro (Finset.mem_univ t), true_and]
      change (if (t : ℕ) < j then (0 : Fin 2) else 1) < (0 : Fin 1).succ ↔ t < j'
      rw [Fin.lt_def (b := j')]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => by decide⟩
      · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩]
    exact Fin.card_Iio j'
  unfold Circle.act
  rw [dite_eq_left_of_eq_true (eq_true (by rw [hc]; exact j.isLt))]
  exact Fin.ext hc

/-! ### Higher homotopy groups at every base point -/

/-- Trivial simplicial homotopy groups at every vertex give trivial topological ones at every point. -/
theorem subsingleton_hg_of_vertices (K : SSet.{0}) [SSet.KanComplex K] (k : ℕ)
    (h : ∀ a : K _⦋0⦌, Subsingleton (KanCx.π K (k + 1) a)) (x : SSet.toTop.obj K) :
    Subsingleton (HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj K) x) := by
  obtain ⟨a, hj⟩ := RealizationPiZero.exists_joined_vertex x
  have : Subsingleton (HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj K) (RealizationPiZero.vertex a)) := by
    have := h a
    exact (vertexPiEquiv K a (k + 1)).symm.injective.subsingleton
  exact (Whitehead.HomotopyGroup.bijective_changeBasePt (k + 1) hj.symm.somePath).2.subsingleton

/-- A simplicial module with vanishing `H_{k+1}` has trivial `π_{k+1}` at every point of its realization. -/
theorem subsingleton_hg_module (G : SimplicialObject (ModuleCat.{0} ℤ)) (k : ℕ)
    (hG : Subsingleton ((moore G).homology (k + 1))) (x : SSet.toTop.obj (U G)) :
    Subsingleton (HomotopyGroup (Fin (k + 1)) (SSet.toTop.obj (U G)) x) :=
  subsingleton_hg_of_vertices (U G) k (fun a => (vertexEquiv G k a).injective.subsingleton) x

end StableAdams.ConnectiveComplexKTheory.HZ
