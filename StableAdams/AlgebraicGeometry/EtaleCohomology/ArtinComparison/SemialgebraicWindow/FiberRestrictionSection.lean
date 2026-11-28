module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiberVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.RetractVanishing
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.FiniteMapGerm
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.ProperBaseChange
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Linear sections of fibre restriction

For a polynomial map `g = (t₁, …, t_r)` on a bounded semialgebraic window `K` and a base point `s`,
there are an open `V ∋ s` and a `k`-linear map `sp : H^j(g⁻¹ s) → H^j(g⁻¹ V)` with `ρ ∘ sp = id`
(`ρ` the actual restriction), in the actual `ConstCoh` model. It is the pullback along a retraction
of a neighbourhood of the fibre onto the fibre.

* `fibreSetW`: the fibre of `g` over `s` inside the window;
* **`semi_fibre_section`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {n r : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]

/-- The fibre over `s` inside the window. -/
abbrev fibreSetW (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (t : Fin r → A) (s : Fin r → ℂ) : Set (TopCat.of (affSemiWin q Q)) :=
  {x | x.1 ∈ cpxZero (fibreT t s)}

/-- **A linear section of restriction to the fibre**, over a neighbourhood of the base point. -/
theorem semi_fibre_section (k : Type) [Field k] (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (hbd : Bornology.IsBounded (semiWin (realSys S) Q)) (t : Fin r → A) (s : Fin r → ℂ) (j : ℕ) :
    ∃ V : Set (Fin r → ℂ), IsOpen V ∧ s ∈ V ∧
      ∃ (h : fibreSetW q Q t s ⊆ (fun x : TopCat.of (affSemiWin q Q) => tupleEval t x.1) ⁻¹' V)
        (sp : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of (fibreSetW q Q t s))) j →ₗ[k]
          ConstCoh.H k (TopCat.toSSet.obj
            (TopCat.of ((fun x : TopCat.of (affSemiWin q Q) => tupleEval t x.1) ⁻¹' V))) j),
        ConstCoh.Hmap k (TopCat.toSSet.map (inclAN h)) j ∘ₗ sp = LinearMap.id := by
  obtain ⟨N, hN, hZN, -, hR⟩ := exists_retract_affSemi q hq S hS (fibreT t s) lift hlift Q hbd
    Set.univ isOpen_univ (Set.subset_univ _)
  obtain ⟨_, ρr, hρr⟩ := hR
  have : CompactSpace (affSemiWin q Q) := compactSpace_affSemiWin q hq S hS Q hbd
  let g : affSemiWin q Q → Fin r → ℂ := fun x => tupleEval t x.1
  have hgc : Continuous g := (continuous_tupleEval t).comp continuous_subtype_val
  have hfib : g ⁻¹' {s} ⊆ N := fun x hx => hZN ((mem_cpxZero_fibreT t s x.1).2 hx)
  obtain ⟨V, hV, hsV, hVN⟩ := exists_open_preimage_subset hgc.isClosedMap hN hfib
  have h : fibreSetW q Q t s ⊆ g ⁻¹' V := fun x hx => by
    show g x ∈ V
    rw [show g x = s from (mem_cpxZero_fibreT t s x.1).1 hx]
    exact hsV
  let ρ : TopCat.of N ⟶ TopCat.of (fibreSetW q Q t s) := TopCat.ofHom ρr
  refine ⟨V, hV, hsV, h, ConstCoh.Hmap k (TopCat.toSSet.map (inclAN hVN)) j ∘ₗ
    ConstCoh.Hmap k (TopCat.toSSet.map ρ) j, ?_⟩
  have hid : inclAN h ≫ inclAN hVN ≫ ρ = 𝟙 _ := by
    ext z : 2
    exact congrArg Subtype.val (hρr z)
  apply LinearMap.ext
  intro e
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  rw [← ConstCoh.Hmap_comp_apply, ← ConstCoh.Hmap_comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    Category.assoc, hid, CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
  rfl

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
