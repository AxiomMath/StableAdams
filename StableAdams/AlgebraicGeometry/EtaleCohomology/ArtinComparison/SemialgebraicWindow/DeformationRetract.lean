module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.Basic
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Deformation-retracting neighbourhoods in semialgebraic windows

The retracting neighbourhoods carry the straight-line
homotopy, and deformation retractions transport along homeomorphisms. So in every bounded semialgebraic window (real
or complex) a closed algebraic subset has arbitrarily small open neighbourhoods `N` that deformation retract onto it.

* `HasDefRetract`, **`defRetract_homeo`**;
* **`exists_defRetract_gen`**, **`exists_defRetract_affSemi`**.
-/

noncomputable section

open Set Topology CategoryTheory MvPolynomial StableAdams.ConnectiveComplexKTheory.SingularLocal StableAdams.EtaleHomotopyType unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

/-- `N` deformation retracts onto `Z ⊆ N`. -/
def HasDefRetract {T : TopCat.{0}} (Z N : Set T) : Prop :=
  ∃ (h : Z ⊆ N) (r : C(N, Z)) (_ : ∀ z : Z, r (Set.inclusion h z) = z),
    Nonempty (ContinuousMap.Homotopy (ContinuousMap.id N)
      ((⟨Set.inclusion h, continuous_inclusion h⟩ : C(Z, N)).comp r))

/-- **Deformation retractions transport along homeomorphisms.** -/
theorem defRetract_homeo {T T' : TopCat.{0}} (Ψ : T ≃ₜ T') {Z N : Set T} (hR : HasDefRetract Z N) :
    HasDefRetract (Ψ '' Z) (Ψ '' N) := by
  obtain ⟨h, r, hr, ⟨H⟩⟩ := hR
  let toN : C(Ψ '' N, N) := ⟨fun x => ⟨Ψ.symm x.1, mem_of_mem_image_homeo Ψ x.2⟩,
    Continuous.subtype_mk (Ψ.symm.continuous.comp continuous_subtype_val) _⟩
  let ofN : C(N, Ψ '' N) := ⟨fun y => ⟨Ψ y.1, Set.mem_image_of_mem Ψ y.2⟩,
    Continuous.subtype_mk (Ψ.continuous.comp continuous_subtype_val) _⟩
  let ofZ : C(Z, Ψ '' Z) := ⟨fun y => ⟨Ψ y.1, Set.mem_image_of_mem Ψ y.2⟩,
    Continuous.subtype_mk (Ψ.continuous.comp continuous_subtype_val) _⟩
  let r' : C(Ψ '' N, Ψ '' Z) := ofZ.comp (r.comp toN)
  have hr' : ∀ z : Ψ '' Z, r' (Set.inclusion (Set.image_mono h) z) = z := fun z => by
    have hz : Ψ.symm z.1 ∈ Z := mem_of_mem_image_homeo Ψ z.2
    have := hr ⟨Ψ.symm z.1, hz⟩
    apply Subtype.ext
    show Ψ (r ⟨Ψ.symm z.1, _⟩).1 = z.1
    have h2 : r ⟨Ψ.symm z.1, h hz⟩ = ⟨Ψ.symm z.1, hz⟩ := this
    rw [h2]
    exact Ψ.apply_symm_apply z.1
  refine ⟨Set.image_mono h, r', hr', ⟨
    { toFun := fun q => ofN (H (q.1, toN q.2))
      continuous_toFun := ofN.continuous.comp (H.continuous.comp (continuous_fst.prodMk
        (toN.continuous.comp continuous_snd)))
      map_zero_left := fun x => by
        apply Subtype.ext
        show Ψ (H (0, toN x)).1 = x.1
        rw [H.apply_zero]
        exact Ψ.apply_symm_apply x.1
      map_one_left := fun x => by
        apply Subtype.ext
        show Ψ (H (1, toN x)).1 = (r' x).1
        rw [H.apply_one]
        rfl }⟩⟩

variable {n : ℕ}

/-- **Arbitrarily small deformation-retracting open neighbourhoods in a bounded semialgebraic window.** -/
theorem exists_defRetract_gen (SX SA Q : Finset (MvPolynomial (Fin n) ℝ)) (hXA : SX ⊆ SA)
    (hbd : Bornology.IsBounded (semiWin SX Q)) (O : Set (TopCat.of (semiWin SX Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ O) :
    ∃ N : Set (TopCat.of (semiWin SX Q)), IsOpen N ∧
      {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} ⊆ N ∧ N ⊆ O ∧
      HasDefRetract {x : TopCat.of (semiWin SX Q) | x.1 ∈ zeroSetF SA} N := by
  obtain ⟨L, Φ, Mv, himA⟩ := exists_marked_model_gen SX SA Q hXA hbd
  have hO' : IsOpen (Φ ⁻¹' O) := hO.preimage Φ.continuous
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.1 hO'
  have hMU : markedSet L Mv ⊆ U := by
    intro t ht
    have h1 : Φ ⟨t, ht.1⟩ ∈ Φ '' markedR L Mv := ⟨⟨t, ht.1⟩, ht, rfl⟩
    rw [himA] at h1
    have hmem : (⟨t, ht.1⟩ : L.real) ∈ Φ ⁻¹' O := hAO h1
    rw [← hUO] at hmem
    exact hmem
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_massNbhd_subset hU hMU
  have hR : HasDefRetract (markedR L Mv) (nbhdR L Mv ε) :=
    ⟨markedR_subset hε, retrR hε1, retrR_incl hε hε1, ⟨homR hε hε1⟩⟩
  rw [← himA]
  refine ⟨Φ '' nbhdR L Mv ε, Φ.isOpenMap _ (isOpen_nbhdR ε), Set.image_mono (markedR_subset hε), ?_,
    defRetract_homeo Φ hR⟩
  rintro _ ⟨u, hu, rfl⟩
  show u ∈ Φ ⁻¹' O
  rw [← hUO]
  exact hεU hu

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Arbitrarily small deformation-retracting open neighbourhoods of a complex closed subset in a window.** -/
theorem exists_defRetract_affSemi (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hq : Function.Surjective q) (S : Finset (MvPolynomial (Fin n) ℂ))
    (hS : Ideal.span (S : Set (MvPolynomial (Fin n) ℂ)) = RingHom.ker q) (T : Finset A)
    (lift : A → MvPolynomial (Fin n) ℂ) (hlift : ∀ a, q (lift a) = a) (Q : Finset (MvPolynomial (Fin (n + n)) ℝ))
    (hbd : Bornology.IsBounded (semiWin (realSys S) Q))
    (O : Set (TopCat.of (affSemiWin q Q))) (hO : IsOpen O)
    (hAO : {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ O) :
    ∃ N : Set (TopCat.of (affSemiWin q Q)), IsOpen N ∧ {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} ⊆ N ∧
      N ⊆ O ∧ HasDefRetract {x : TopCat.of (affSemiWin q Q) | x.1 ∈ cpxZero T} N := by
  classical
  let Ψ : TopCat.of (semiWin (realSys S) Q) ≃ₜ TopCat.of (affSemiWin q Q) := (affSemiWinHomeo q hq S hS Q).symm
  have hXA : realSys S ⊆ realSys (S ∪ T.image lift) := realSys_mono Finset.subset_union_left
  have hZ := affSemi_image_zero q hq S hS T lift hlift Q
  have hO' : IsOpen (Ψ ⁻¹' O) := hO.preimage Ψ.continuous
  obtain ⟨N, hN, hZN, hNO, hR⟩ := exists_defRetract_gen (realSys S) _ Q hXA hbd (Ψ ⁻¹' O) hO'
    (fun y hy => hAO (hZ ▸ Set.mem_image_of_mem Ψ hy))
  rw [← hZ]
  refine ⟨Ψ '' N, Ψ.isOpenMap _ hN, Set.image_mono hZN, ?_, defRetract_homeo Ψ hR⟩
  rintro _ ⟨y, hy, rfl⟩; exact hNO hy

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
