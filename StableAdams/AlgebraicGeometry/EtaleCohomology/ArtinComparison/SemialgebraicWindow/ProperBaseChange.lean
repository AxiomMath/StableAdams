module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberVanishing
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapGerm
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing near a fibre of a polynomial map on a compact semialgebraic window

Let `K = affSemiWin q Q` be a bounded (hence compact) semialgebraic window in `AffPt A` and
`g = (t₁, …, t_r) : K → ℂ^r` a polynomial map. For every `s ∈ ℂ^r`, in the actual `ConstCoh` model,
a class on `K` vanishing on the fibre `g⁻¹(s)` vanishes on `g⁻¹(V)` for an open `V ∋ s`. This is the
injectivity half of the germ statement `(R^n g_* 𝔽)_s ≅ H^n(g⁻¹ s)` (proper base change at a point)
for the windowed map.

* `compactSpace_affSemiWin`;
* **`semi_fibre_zero`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n r : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- A bounded semialgebraic complex window is compact. -/
lemma compactSpace_affSemiWin (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q)
    (S : Finset (MvPolynomial (Fin n) ℂ)) (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (Q : Finset (MvPolynomial (Fin (n + n)) ℝ)) (hbd : Bornology.IsBounded (semiWin (realSys S) Q)) :
    CompactSpace (affSemiWin q Q) := by
  have : CompactSpace (semiWin (realSys S) Q) := isCompact_iff_compactSpace.1 (isCompact_semiWin _ _ hbd)
  exact (affSemiWinHomeo q hq S hS Q).symm.compactSpace

/-- **Proper base change, injectivity half**: a class on the compact window vanishing on a fibre of a polynomial map
vanishes over a neighbourhood of the base point. -/
theorem semi_fibre_zero (k : Type) [Field k] (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (hbd : Bornology.IsBounded (semiWin (realSys S) Q)) (t : Fin r → A) (s : Fin r → ℂ) {m : ℕ}
    (c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (affSemiWin q Q))) m)
    (hc : ConstCoh.Hmap k (TopCat.toSSet.map
      (inclU {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero (fibreT t s)})) m c = 0) :
    ∃ V : Set (Fin r → ℂ), IsOpen V ∧ s ∈ V ∧
      ConstCoh.Hmap k (TopCat.toSSet.map
        (inclU ((fun x : TopCat.of (affSemiWin q Q) => tupleEval t x.1) ⁻¹' V))) m c = 0 := by
  obtain ⟨N, hN, hZN, -, hN0⟩ := affSemi_restrict_zero k q hq S hS (fibreT t s) lift hlift Q hbd c hc
    Set.univ isOpen_univ (Set.subset_univ _)
  have : CompactSpace (affSemiWin q Q) := compactSpace_affSemiWin q hq S hS Q hbd
  let g : affSemiWin q Q → Fin r → ℂ := fun x => tupleEval t x.1
  have hgc : Continuous g := (continuous_tupleEval t).comp continuous_subtype_val
  have hfib : g ⁻¹' {s} ⊆ N := fun x hx => hZN ((mem_cpxZero_fibreT t s x.1).2 hx)
  obtain ⟨V, hV, hsV, hVN⟩ := exists_open_preimage_subset hgc.isClosedMap hN hfib
  exact ⟨V, hV, hsV, restrict_zero_mono k hVN c hN0⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
