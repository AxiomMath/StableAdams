module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Coinvariants
public import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.Coefficients
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.FilteredSpectralSequence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite generation along the Serre spectral sequence of a fibration over a simply connected base

For `p : X ⟶ B` with `Sing p` a Kan fibration, `B` path connected and simply connected, `b₀ : B`,
`F = p⁻¹(b₀)`, and a commutative ring `R` with finitely generated additive group (e.g. `ULift.{u} ℤ`),
with homology the actual `StableAdams.ArithmeticFractureSquare.SerreSS.singH R`:

* `monodromy_trivial`: monodromy is trivial (it factors through the fundamental groupoid);
* `fg_E2`: `E²_{a,b} ≅ H_a(B; H_b(F))` (`serreSecondPageConstant`) is finitely generated when
  `H_j(B)` is for `j ≤ a` and `H_b(F)` is (`fg_homology_normalized_coeff`);
* **`fg_total`**: `H_n(X)` is finitely generated if `H_a(B)` is for `a ≤ n` and `H_b(F)` for `b ≤ n`;
* **`fg_fibre`**: `H_n(F)` is finitely generated if `H_n(X)` is, `H_a(B)` is for `a ≤ n + 1` and
  `H_b(F)` is for `b < n` (left edge, `serreLeftEdgeCoinv` with trivial coinvariant relation);
* **`fg_base`**: `H_n(B)` is finitely generated if `F` is path connected, `H_n(X)` is, `H_a(B)` is
  for `a < n` and `H_b(F)` for `b < n` (bottom row, `serre_bottom_row`).
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.FieldDuality StableAdams.ArithmeticFractureSquare.SerreSS
  StableAdams.ArithmeticFractureSquare.SerreSingularTransport SSet.modelCategoryQuillen HomotopicalAlgebra
  StableAdams.ArithmeticFractureSquare.SimplicialModel

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable (Λ : Type u) [CommRing Λ] [Fact (AddGroup.FG Λ)]
  {X Bs : TopCat.{u}} (p : X ⟶ Bs) [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace Bs]
  [SimplyConnectedSpace Bs] (b₀ : Bs)

omit [Fact (AddGroup.FG Λ)] [PathConnectedSpace Bs] in
/-- Over a simply connected base the monodromy is trivial. -/
theorem monodromy_trivial (b : ℕ) (γ : Path b₀ b₀) : (monodromy Λ b p γ).hom = 𝟙 _ := by
  have hγ : @Eq (FundamentalGroupoid.mk b₀ ⟶ FundamentalGroupoid.mk b₀)
      (Path.Homotopic.Quotient.mk γ) (𝟙 (FundamentalGroupoid.mk b₀)) := by
    change Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl b₀)
    exact Quotient.sound (SimplyConnectedSpace.paths_homotopic γ (Path.refl b₀))
  change (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.monodromySystem Λ b p).map
    (Path.Homotopic.Quotient.mk γ) = 𝟙 _
  rw [hγ, CategoryTheory.Functor.map_id]

omit [Fact (AddGroup.FG Λ)] in
theorem fg_singH_iff_NH (Y : TopCat.{u}) (n : ℕ) :
    AddGroup.FG (singH Λ Y n) ↔ FGM (((TopCat.toSSet.obj Y).normalizedChainComplex (ModuleCat.of Λ Λ)).homology n) :=
  fg_iff_of_addEquiv (hcEquivHomology (singChains Λ Y) n).toAddEquiv

/-- **`E²` is finitely generated.** -/
theorem fg_E2 (a b : ℕ) (hB : ∀ j ≤ a, AddGroup.FG (singH Λ Bs j))
    (hF : AddGroup.FG (singH Λ (fiberTop p b₀) b)) :
    AddGroup.FG (E (serreFiltration Λ p) 1 (a : ℤ) (a + b)) := by
  refine fg_of_addEquiv (serreSecondPageConstant Λ b p b₀ a (monodromy_trivial Λ p b₀ b)).symm.toAddEquiv ?_
  exact fg_homology_normalized_coeff _ a (fun j hj => (fg_singH_iff_NH Λ Bs j).1 (hB j hj)) _
    ((fg_singH_iff_NH Λ _ b).1 hF)

/-- `E²` at an arbitrary integer position, in terms of the base and fibre degrees. -/
theorem fg_E2' (a : ℤ) (n : ℕ) (hB : ∀ j : ℕ, (j : ℤ) ≤ a → AddGroup.FG (singH Λ Bs j))
    (hF : ∀ b : ℕ, (b : ℤ) + a = n → 0 ≤ a → AddGroup.FG (singH Λ (fiberTop p b₀) b)) :
    AddGroup.FG (E (serreFiltration Λ p) 1 a n) := by
  rcases lt_or_ge a 0 with ha | ha
  · have : Subsingleton (E (serreFiltration Λ p) 1 a n) :=
      ⟨fun e e' => (serrePage_eq_zero Λ p (Or.inl ha) e).trans (serrePage_eq_zero Λ p (Or.inl ha) e').symm⟩
    exact fg_of_subsingleton
  rcases lt_or_ge (n : ℤ) a with hn | hn
  · have : Subsingleton (E (serreFiltration Λ p) 1 a n) :=
      ⟨fun e e' => (serrePage_eq_zero Λ p (Or.inr hn) e).trans (serrePage_eq_zero Λ p (Or.inr hn) e').symm⟩
    exact fg_of_subsingleton
  obtain ⟨a', rfl⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, (Int.toNat_of_nonneg ha).symm⟩
  obtain ⟨b, rfl⟩ : ∃ b : ℕ, n = a' + b := ⟨n - a', by omega⟩
  exact fg_E2 Λ p b₀ a' b (fun j hj => hB j (by exact_mod_cast hj)) (hF b (by push_cast; ring) ha)

theorem fg_E_page (r : ℕ) (hr : 1 ≤ r) (a : ℤ) (n : ℕ)
    (hB : ∀ j : ℕ, (j : ℤ) ≤ a → AddGroup.FG (singH Λ Bs j))
    (hF : ∀ b : ℕ, (b : ℤ) + a = n → 0 ≤ a → AddGroup.FG (singH Λ (fiberTop p b₀) b)) :
    AddGroup.FG (E (serreFiltration Λ p) r a n) := by
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hr'
    · exact fg_E2' Λ p b₀ a n hB hF
    · exact fg_E_succ _ r a n (ih hr')

/-- **The abutment.** -/
theorem fg_total (n : ℕ) (hB : ∀ a ≤ n, AddGroup.FG (singH Λ Bs a))
    (hF : ∀ b ≤ n, AddGroup.FG (singH Λ (fiberTop p b₀) b)) : AddGroup.FG (singH Λ X n) :=
  fg_Hc_of_Einf (serreFiltration_firstQuadrant Λ p) n fun a ha =>
    fg_E_page Λ p b₀ (n + 1) (by omega) a n (fun j hj => hB j (by omega))
      (fun b hb _ => hF b (by omega))

/-- The coinvariant relation vanishes over a simply connected base. -/
theorem coinvRel_eq_bot (n : ℕ) : coinvRel Λ n p b₀ = ⊥ := by
  rw [coinvRel, Submodule.span_eq_bot]
  rintro _ ⟨γ, h, rfl⟩
  rw [monodromy_trivial Λ p b₀ n γ]
  simp

/-- **The fibre edge.** -/
theorem fg_fibre (n : ℕ) (hB : ∀ a ≤ n + 1, AddGroup.FG (singH Λ Bs a))
    (hX : AddGroup.FG (singH Λ X n)) (hF : ∀ b < n, AddGroup.FG (singH Λ (fiberTop p b₀) b)) :
    AddGroup.FG (singH Λ (fiberTop p b₀) n) := by
  set Fl := serreFiltration Λ p
  have hFQ := serreFiltration_firstQuadrant Λ p
  -- downward induction on the page
  have key : ∀ k, k ≤ n → AddGroup.FG (E Fl (n + 1 - k) 0 n) := by
    intro k
    induction k with
    | zero => intro _; exact fg_Einf_of_Hc hFQ 0 n le_rfl (by omega) hX
    | succ k ih =>
      intro hk
      have e : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
      have hnext := ih (by omega)
      rw [e] at hnext
      refine fg_E_of_neighbours Fl (n + 1 - (k + 1)) 0 n hnext ?_ ?_
      · refine fg_E_page Λ p b₀ _ (by omega) _ _ (fun j hj => hB j ?_) (fun b hb ha0 => hF b ?_)
        · have : (j : ℤ) ≤ ((n + 1 - (k + 1) : ℕ) : ℤ) + 1 := by simpa using hj
          omega
        · have : (b : ℤ) + (((n + 1 - (k + 1) : ℕ) : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by simpa using hb
          omega
      · have : Subsingleton (E Fl (n + 1 - (k + 1)) (0 - ((n + 1 - (k + 1) : ℕ) + 1)) (n - 1)) :=
          ⟨fun e e' => (serrePage_eq_zero Λ p (Or.inl (by omega)) e).trans
            (serrePage_eq_zero Λ p (Or.inl (by omega)) e').symm⟩
        exact fg_of_subsingleton
  have h1 := key n le_rfl
  rw [show n + 1 - n = 1 by omega] at h1
  have hC := fg_of_addEquiv (serreLeftEdgeCoinv Λ n p b₀).toAddEquiv h1
  have hNH : FGM (NH Λ n (TopCat.toSSet.obj (fiberTop p b₀))) := by
    have e := Submodule.quotEquivOfEqBot (coinvRel Λ n p b₀) (coinvRel_eq_bot Λ p b₀ n)
    exact fg_of_addEquiv e.toAddEquiv hC
  exact (fg_singH_iff_NH Λ _ n).2 hNH

/-- **The base edge.** -/
theorem fg_base [PathConnectedSpace (p.hom ⁻¹' {b₀})] (n : ℕ)
    (hB : ∀ a < n, AddGroup.FG (singH Λ Bs a)) (hX : AddGroup.FG (singH Λ X n))
    (hF : ∀ b < n, AddGroup.FG (singH Λ (fiberTop p b₀) b)) : AddGroup.FG (singH Λ Bs n) := by
  set Fl := serreFiltration Λ p
  have hFQ := serreFiltration_firstQuadrant Λ p
  have key : ∀ k, k ≤ n → AddGroup.FG (E Fl (n + 1 - k) n n) := by
    intro k
    induction k with
    | zero => intro _; exact fg_Einf_of_Hc hFQ n n (by omega) (by omega) hX
    | succ k ih =>
      intro hk
      have e : n + 1 - k = (n + 1 - (k + 1)) + 1 := by omega
      have hnext := ih (by omega)
      rw [e] at hnext
      refine fg_E_of_neighbours Fl (n + 1 - (k + 1)) n n hnext ?_ ?_
      · have : Subsingleton (E Fl (n + 1 - (k + 1)) (n + ((n + 1 - (k + 1) : ℕ) + 1)) (n + 1)) :=
          ⟨fun e e' => (serrePage_eq_zero Λ p (Or.inr (by push_cast; omega)) e).trans
            (serrePage_eq_zero Λ p (Or.inr (by push_cast; omega)) e').symm⟩
        exact fg_of_subsingleton
      · refine fg_E_page Λ p b₀ _ (by omega) _ _ (fun j hj => hB j ?_) (fun b hb ha0 => hF b ?_)
        · have : (j : ℤ) ≤ (n : ℤ) - (((n + 1 - (k + 1) : ℕ) : ℤ) + 1) := hj
          omega
        · have : (b : ℤ) + ((n : ℤ) - (((n + 1 - (k + 1) : ℕ) : ℤ) + 1)) = ((n - 1 : ℕ) : ℤ) := hb
          omega
  have h1 := key n le_rfl
  rw [show n + 1 - n = 1 by omega] at h1
  exact fg_of_addEquiv (AddEquiv.ofBijective (serreBottomRowMap Λ p n).toAddMonoidHom
    (serre_bottom_row Λ p b₀ n).2.1) h1

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
