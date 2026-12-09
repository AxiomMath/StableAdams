module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.Grassmannian.InfiniteLocalTriviality
import StableAdams.Topology.Homotopy.SerreFibration.ContractibleBase
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy groups of `G∞(n)` are the shifted homotopy groups of the fibre of `q∞`

* **`bijective_fibBoundary_of_contractible`**: for a Serre fibration `p : E → B` with contractible total space,
  the connecting map `∂ : π_{k+1}(B, b) → π_k(F_b, e)` of the long exact sequence
  (`StableAdams.ArithmeticFractureSquare.Serre.fibBoundary`) is a bijection, for every `k ≥ 0` (including `π₁(B) → π₀(F)`) and every base
  point. Surjectivity is exactness at `π_k(F)` (`range_fibBoundary_eq`). Injectivity holds because the lifting
  action of `π_{k+1}(B)` on `π_k(F)` (`liftAct_mul`, `liftAct_one`) has stabilizer the image of `π_{k+1}(E) = 1`
  (`stabilizer_eq_range`);
* **`bijective_fibBoundary_qInf`**: for `q∞ : F∞(n) → G∞(n)`, which is a Serre fibration with contractible total space
  (`isSerreFibration_qInf`, `contractibleSpace_Finf`), `∂ : π_{k+1}(G∞(n), b) ≅ π_k(q∞⁻¹(b), e)` for every
  `n`, `k`, `b`, `e`. The fibres are the free `U(n)`-orbits of `exists_actInf_of_qInf_eq`.
-/

noncomputable section

open Set Function StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **The connecting map of a Serre fibration with contractible total space is bijective.** -/
theorem bijective_fibBoundary_of_contractible {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    [ContractibleSpace E] (p : C(E, B)) (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    Bijective (fibBoundary hp e n) := by
  have hE : ∀ m, Subsingleton (HomotopyGroup (Fin m) E e.1) := fun m =>
    Principalization.subsingleton_homotopyGroup_of_contractible E m e.1
  let c0 : HomotopyGroup (Fin n) (fiber p b) e := ⟦GenLoop.const⟧
  constructor
  · have key : ∀ x : HomotopyGroup (Fin (n + 1)) B b,
        liftAct hp e n x ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧ → x = 1 := by
      intro x hx
      have hx' : x ∈ {g | liftAct hp e n g ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧} := hx
      have h1 : (1 : HomotopyGroup (Fin (n + 1)) B b) ∈
          {g | liftAct hp e n g ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧} := liftAct_one hp e n _
      rw [stabilizer_eq_range hp e n] at hx' h1
      obtain ⟨a, rfl⟩ := hx'
      obtain ⟨a', ha'⟩ := h1
      have := hE (n + 1)
      rw [Subsingleton.elim a a', ha']
    intro g g' h
    have h2 : liftAct hp e n (g'⁻¹ * g) c0 = c0 := by
      rw [liftAct_mul]
      change liftAct hp e n g'⁻¹ (fibBoundary hp e n g) = _
      rw [h]
      change liftAct hp e n g'⁻¹ (liftAct hp e n g' c0) = _
      rw [← liftAct_mul, inv_mul_cancel, liftAct_one]
    exact (inv_mul_eq_one.mp (key _ h2)).symm
  · intro c
    have : c ∈ Set.range (fibBoundary hp e n) := by
      rw [range_fibBoundary_eq hp e n]
      exact (hE n).elim _ _
    exact this

/-- **`π_{k+1}(G∞(n)) ≅ π_k` of the fibre of `q∞`**, through the actual connecting map. -/
theorem bijective_fibBoundary_qInf (n k : ℕ) {b : Ginf n} (e : fiber (qInfC n) b) :
    Bijective (fibBoundary isSerreFibration_qInf e k) := by
  have := contractibleSpace_Finf n
  exact bijective_fibBoundary_of_contractible (qInfC n) isSerreFibration_qInf e k

end StableAdams.ConnectiveComplexKTheory.KGeom
