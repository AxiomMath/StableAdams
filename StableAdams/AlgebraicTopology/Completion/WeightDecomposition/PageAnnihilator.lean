module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.SecondPage
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Annihilating polynomials pass to the later pages

For a filtration-preserving chain endomorphism `Φ` of a filtered complex, if a polynomial `p`
annihilates the induced map on page `E^{r+1}_{a,n}` it annihilates the induced map on page
`E^{r+2}_{a,n}` (`aeval_Emap_succ_eq_zero`): a representative `x` of `E^{r+2}` has `p(Φ) x`
vanishing on `E^{r+1}`, hence on `E^{r+2}` by `nextPageEquiv`. In particular `NoTwo` propagates
(`noTwo_Emap_of_le`), and for the multiplication-by-`2` endomorphism of a linear fibration with
connected base and kernel every page `r ≥ 1` has no weight one off the axes (`noTwo_psiF`).
-/

open CategoryTheory Polynomial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS

open StableAdams.ArithmeticFractureSquare.FilteredSpectral

section Generic

variable {R : Type u} [Field R] {C : ChainComplex (ModuleCat.{u} R) ℕ} {Fl : Filtration C}
  (Φ : FilteredHom Fl Fl)

/-- `Φ` restricted to the representatives `Zʳ⁺²_{a,n}`. -/
def restrictZ (r : ℕ) (a : ℤ) (n : ℕ) : Module.End R (Zr Fl (r + 1 + 1) a n) :=
  (Φ.φ.f n).hom.restrict fun _ hx => Φ.mem_Zr hx

/-- The class map `Zʳ⁺² → E^{r+2}`. -/
def clsSucc (r : ℕ) (a : ℤ) (n : ℕ) : Zr Fl (r + 1 + 1) a n →ₗ[R] E Fl (r + 1) a n :=
  Submodule.mkQ _

/-- The class map `Zʳ⁺² → E^{r+1}`. -/
def clsPrev (r : ℕ) (a : ℤ) (n : ℕ) : Zr Fl (r + 1 + 1) a n →ₗ[R] E Fl r a n :=
  (Submodule.mkQ _).comp (Submodule.inclusion (Zr_anti Fl (by omega) a n))

lemma clsSucc_restrictZ (r : ℕ) (a : ℤ) (n : ℕ) (z : Zr Fl (r + 1 + 1) a n) :
    clsSucc r a n (restrictZ Φ r a n z) = Φ.Emap (r + 1) a n (clsSucc r a n z) := rfl

lemma clsPrev_restrictZ (r : ℕ) (a : ℤ) (n : ℕ) (z : Zr Fl (r + 1 + 1) a n) :
    clsPrev r a n (restrictZ Φ r a n z) = Φ.Emap r a n (clsPrev r a n z) := rfl

lemma clsSucc_eq_zero_of_clsPrev (r : ℕ) (a : ℤ) (n : ℕ) (z : Zr Fl (r + 1 + 1) a n)
    (hz : clsPrev r a n z = 0) : clsSucc r a n z = 0 := by
  apply (nextPageEquiv Fl r a n).injective
  rw [map_zero]
  change nextPageEquiv Fl r a n (mkE Fl z.1 z.2) = 0
  rw [nextPageEquiv_mkE]
  have h0 : (⟨mkE Fl z.1 (Zr_anti Fl (by omega) a n z.2), mem_ker_dr Fl z.1 z.2⟩ :
      LinearMap.ker (dr Fl r a n)) = 0 := Subtype.ext hz
  rw [h0]
  rfl

/-- **Annihilating polynomials pass to the next page.** -/
theorem aeval_Emap_succ_eq_zero (r : ℕ) (a : ℤ) (n : ℕ) (p : R[X])
    (h : aeval (Φ.Emap r a n) p = 0) : aeval (Φ.Emap (r + 1) a n) p = 0 := by
  refine LinearMap.ext fun e => ?_
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ e
  change aeval (Φ.Emap (r + 1) a n) p (clsSucc r a n z) = 0
  rw [← aeval_intertwine (clsSucc r a n) (clsSucc_restrictZ Φ r a n) p z]
  apply clsSucc_eq_zero_of_clsPrev
  rw [aeval_intertwine (clsPrev r a n) (clsPrev_restrictZ Φ r a n) p z, h, LinearMap.zero_apply]

theorem aeval_Emap_eq_zero_of_le {r s : ℕ} (hrs : r ≤ s) (a : ℤ) (n : ℕ) (p : R[X])
    (h : aeval (Φ.Emap r a n) p = 0) : aeval (Φ.Emap s a n) p = 0 := by
  induction s, hrs using Nat.le_induction with
  | base => exact h
  | succ s _ ih => exact aeval_Emap_succ_eq_zero Φ s a n p ih

theorem noTwo_Emap_of_le {r s : ℕ} (hrs : r ≤ s) (a : ℤ) (n : ℕ) (h : NoTwo (Φ.Emap r a n)) :
    NoTwo (Φ.Emap s a n) := by
  obtain ⟨p, hp, hp0⟩ := h
  exact ⟨p, hp, aeval_Emap_eq_zero_of_le Φ hrs a n p hp0⟩

end Generic

section Linear

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights HomotopicalAlgebra

variable {R : Type u} [Field R] [CharZero R] {A B : SimplicialObject (ModuleCat.{u} R)}
  (φ : A ⟶ B) [Fibration (Umap φ)] (hφ : ∀ n, Function.Surjective (φ.app n).hom)
  (hK : Subsingleton ((moore (kerObj φ)).homology 0))
  (hB : Subsingleton ((moore B).homology 0))

include hφ hK hB in
/-- **No weight one off the axes on every page `r ≥ 1`.** -/
theorem noTwo_psiF (r : ℕ) (hr : 1 ≤ r) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    NoTwo ((psiF φ).Emap r a (a + b)) :=
  noTwo_Emap_of_le (psiF φ) hr _ _ (noTwo_E_one φ hφ hK hB a b ha hb)

end Linear

end StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS
