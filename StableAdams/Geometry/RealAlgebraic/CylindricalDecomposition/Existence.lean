module

public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.DerivativeClosure
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.CylinderCell
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.QuasiMonicCoordinateChange

@[expose] public section

/-!
# Cylindrical algebraic decomposition

`IsCAD n 𝒞`: `𝒞` is a cylindrical decomposition of `ℝⁿ` up to a polynomial homeomorphism at each
level: for `n + 1`, the cells are the images under a homeomorphism `Φ` of the graphs and bands of a
quasi-monic `G` with simple root witnesses (`SimpleWit`), delineable over every cell of a
decomposition `𝒞'` of `ℝⁿ`.

`exists_cad`: every finite family of real polynomials admits a finite covering decomposition into
preconnected cells on each of which every member of the family has constant sign. The coordinate
change at each level is Nagata's (`Nagata.tau`), and the base decomposition is adapted to the
projection polynomials `projPoly`, which fix the number of distinct complex roots.
-/

noncomputable section

open MvPolynomial Set

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- **Cylindrical algebraic decompositions.** -/
def IsCAD : (n : ℕ) → Set (Set (Fin n → ℝ)) → Prop
  | 0, 𝒞 => 𝒞 = {Set.univ}
  | n + 1, 𝒞 => ∃ (Φ : (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ)) (𝒞' : Set (Set (Fin n → ℝ)))
      (G : MvPolynomial (Fin (n + 1)) ℝ) (r : Set (Fin n → ℝ) → ℕ),
      IsCAD n 𝒞' ∧ 𝒞'.Finite ∧ ⋃₀ 𝒞' = univ ∧ QuasiMonic G ∧ SimpleWit G ∧
      (∀ C ∈ 𝒞', IsPreconnected C ∧ Delin G C ∧ ∀ s ∈ C, secNum G s = r C) ∧
      𝒞 = ⋃ C ∈ 𝒞', (fun S => Φ '' S) '' cylCells G C (r C)

lemma zero_or_ne_of_signInv {m : ℕ} {P : MvPolynomial (Fin m) ℝ} {C : Set (Fin m → ℝ)}
    (h : SignInv P C) :
    (∀ s ∈ C, MvPolynomial.eval s P = 0) ∨ (∀ s ∈ C, MvPolynomial.eval s P ≠ 0) := by
  by_cases hz : ∃ s ∈ C, MvPolynomial.eval s P = 0
  · obtain ⟨s, hs, h0⟩ := hz
    left
    intro t ht
    have := h t ht s hs
    rw [h0, sign_zero] at this
    exact sign_eq_zero_iff.1 this
  · push Not at hz
    exact Or.inr hz

/-- **Existence of cylindrical algebraic decompositions** adapted to a finite family. -/
theorem exists_cad : ∀ (n : ℕ) (F : Finset (MvPolynomial (Fin n) ℝ)), ∃ 𝒞 : Set (Set (Fin n → ℝ)),
    IsCAD n 𝒞 ∧ 𝒞.Finite ∧ ⋃₀ 𝒞 = univ ∧ (∀ C ∈ 𝒞, IsPreconnected C) ∧
      ∀ C ∈ 𝒞, ∀ P ∈ F, SignInv P C
  | 0, F => by
    refine ⟨{univ}, rfl, finite_singleton _, sUnion_singleton _, ?_, ?_⟩
    · rintro C rfl
      exact Set.subsingleton_of_subsingleton.isPreconnected
    · rintro C rfl P - x - y -
      rw [Subsingleton.elim x y]
  | n + 1, F => by
    classical
    set F0 := F.filter (· ≠ 0)
    have h0 : (0 : MvPolynomial (Fin (n + 1)) ℝ) ∉ F0 := by simp [F0]
    set f := F0.prod id
    set Φ := Nagata.tau f
    have hQM : ∀ P ∈ F0, QuasiMonic (Nagata.T f P) := fun P hP =>
      Nagata.isUnit_leadingCoeff_family F0 h0 hP
    set D0 := F0.image (Nagata.T f)
    have hD0 : ∀ Q ∈ D0, QuasiMonic Q := by
      intro Q hQ; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hQ; exact hQM P hP
    set Dc := derivClosure D0
    have hDc : ∀ Q ∈ Dc, QuasiMonic Q := fun Q hQ => quasiMonic_of_mem_derivClosure hD0 hQ
    set G := ∏ Q ∈ Dc, Q
    have hG : QuasiMonic G := quasiMonic_prod _ _ hDc
    have hSW : SimpleWit G := simpleWit_prod_derivClosure D0 hD0
    set Fs : Finset (MvPolynomial (Fin (n + 1)) ℝ) := insert G Dc
    have hFs : ∀ Q ∈ Fs, QuasiMonic Q := by
      intro Q hQ
      rcases Finset.mem_insert.1 hQ with rfl | hQ
      · exact hG
      · exact hDc Q hQ
    set F' := Fs.biUnion fun Q => (Finset.range (fdeg Q + 1)).image (projPoly Q)
    obtain ⟨𝒞', hcad', hfin', hcov', hconn', hsign'⟩ := exists_cad n F'
    have hdelin : ∀ C ∈ 𝒞', ∀ Q ∈ Fs, Delin Q C := by
      intro C hC Q hQ
      refine delin_of_projPoly (hFs Q hQ) (hconn' C hC) fun k hk => zero_or_ne_of_signInv ?_
      refine hsign' C hC _ (Finset.mem_biUnion.2 ⟨Q, hQ, Finset.mem_image.2 ⟨k, ?_, rfl⟩⟩)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le hk)
    choose! r hr using fun C (hC : C ∈ 𝒞') => (hdelin C hC G (Finset.mem_insert_self _ _)).num_const
    refine ⟨⋃ C ∈ 𝒞', (fun S => Φ '' S) '' cylCells G C (r C),
      ⟨Φ, 𝒞', G, r, hcad', hfin', hcov', hG, hSW, fun C hC => ⟨hconn' C hC,
        hdelin C hC G (Finset.mem_insert_self _ _), hr C hC⟩, rfl⟩, ?_, ?_, ?_, ?_⟩
    · exact hfin'.biUnion fun C _ => (cylCells_finite G C _).image _
    · refine eq_univ_of_forall fun x => ?_
      have hx : Fin.tail (Φ.symm x) ∈ ⋃₀ 𝒞' := by rw [hcov']; trivial
      obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 hx
      obtain ⟨S, hS, hxS⟩ := mem_cyl_cover G C (r C) (hr C hC) hxC
      refine mem_sUnion.2 ⟨Φ '' S, mem_biUnion hC ⟨S, hS, rfl⟩, ⟨Φ.symm x, hxS, by simp⟩⟩
    · intro D hD
      obtain ⟨C, hC, S, hS, rfl⟩ := by simpa using hD
      refine IsPreconnected.image ?_ _ Φ.continuous.continuousOn
      have hD' := hdelin C hC G (Finset.mem_insert_self _ _)
      rcases hS with ⟨j, -, rfl⟩ | ⟨j, hj, rfl⟩
      · exact isPreconnected_graphCell (hconn' C hC) hD' j
      · exact isPreconnected_bandCell (hconn' C hC) hD' (hr C hC) j hj
    · intro D hD P hP
      obtain ⟨C, hC, S, hS, rfl⟩ := by simpa using hD
      by_cases hP0 : P = 0
      · subst hP0
        intro x _ y _
        simp
      have hPF0 : P ∈ F0 := Finset.mem_filter.2 ⟨hP, hP0⟩
      set Q := Nagata.T f P
      have hQDc : Q ∈ Dc := subset_derivClosure D0 (Finset.mem_image_of_mem _ hPF0)
      have hQ : Q ∈ Fs := Finset.mem_insert_of_mem hQDc
      have hGQ : G = Q * ∏ Q' ∈ Dc.erase Q, Q' := (Finset.mul_prod_erase Dc id hQDc).symm
      have hSQ : SignInv Q S := by
        have hD' := hdelin C hC G (Finset.mem_insert_self _ _)
        rcases hS with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
        · exact signInv_graphCell (hconn' C hC) hD' hG (hr C hC) hGQ (hFs Q hQ)
            (hdelin C hC Q hQ) hj
        · exact signInv_bandCell (hconn' C hC) hD' hG (hr C hC) hGQ j hj
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have h1 := Nagata.eval_T f P x
      have h2 := Nagata.eval_T f P y
      rw [show Φ x = Nagata.tau f x from rfl, show Φ y = Nagata.tau f y from rfl, ← h1, ← h2]
      exact hSQ x hx y hy


end StableAdams.ConnectiveComplexKTheory.SingularLocal
